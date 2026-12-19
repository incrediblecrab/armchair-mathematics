```python
import ctypes as ct
import itertools as it
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from collections import Counter
import numpy as np

# Select an anchor by an upper bound on the number of oriented shape tuples
# it permits. If its exact stabilizer is H, its image modulo H is aperiodic,
# so each summand's image must itself be aperiodic.
V=np.arange(65536,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
add=np.array([[(i+j)%4+4*((i//4+j//4)%4) for j in range(16)] for i in range(16)],dtype=np.uint16)
T=np.zeros((16,65536),dtype=np.uint16)
S=np.zeros((65536,17),dtype=np.uint16)
S[:,0]=1
for i in range(16):
    p=1<<i
    T[:,p:2*p]=T[:,:p]|(np.uint16(1)<<add[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|T[i,S[:p,:-1]]
stab=np.sum((T==V[None,:]).astype(np.uint32)*(1<<np.arange(16,dtype=np.uint32))[:,None],axis=0).astype(np.uint16)
H=[1,5,15,0x0505,0x0f0f]
Q=np.array([16//h.bit_count() for h in H])
classes=[V[(pc==k)&(T.min(axis=0)==V)].astype(np.uint16) for k in range(9)]
O=np.zeros((9,9,5),dtype=np.int16)
z=np.zeros((9,9),dtype=bool)
hist=np.zeros((5,9,9,16),dtype=float)
sat=[]
for a,h in enumerate(H):
    fill=np.bitwise_or.reduce(T[[i for i in range(16) if h>>i&1]],axis=0)
    sat.append(fill)
    for k in range(1,9):
        for j in range(k+1):
            col=S[classes[k],j]
            im=fill[col]
            d=pc[im]//h.bit_count()-1
            O[k,j,a]=d.min()
            d=d[stab[im]==h]
            hist[a,k,j]=np.bincount(d,minlength=16)
            if j%4==0:z[k,j]=np.all(col&1)
# Accepted high XOR values for each forbidden mask and low-part contribution.
neg=lambda a: (-int(a))%4+4*((-int(a)//4)%4) if False else ((-(int(a)%4))%4+4*((-(int(a)//4))%4))
allow=np.zeros((16,65536),dtype=np.uint8)
for b in range(16):
    for v,p in enumerate((0,2,8,10)):
        allow[b]|=((V&(1<<neg(add[b,p])))==0).astype(np.uint8)<<v

maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3 for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
@lru_cache(None)
def orientations(groups):
    out=[]
    def visit(k,free,sg,seq):
        if k==len(groups):
            out.append(seq);return
        seen=set()
        for I in it.combinations(sorted(free),groups[k]):
            if I in seen:continue
            im=np.sort(maps[sg][:,I],axis=1)
            seen.update(map(tuple,im.tolist()))
            visit(k+1,free-set(I),sg[np.all(im==I,axis=1)],seq+I)
    visit(0,set(range(9)),np.arange(432),())
    return np.array(out,dtype=np.int16)
def parts(left,top,m):
    if not m:
        if left==0:yield ()
        return
    for k in range(min(top,left-m+1),(left+m-1)//m-1,-1):
        for r in parts(left-k,k,m-1):yield (k,)+r
def patterns(s):
    out=[]
    def rec(i,left,j):
        if i==len(s):
            if not left:out.append(j)
            return
        for t in range(max(0,left-sum(s[i+1:])),min(s[i],left)+1):
            rec(i+1,left-t,j+(t,))
    rec(0,12,())
    return np.array(out,dtype=np.int16)
def anchor_bounds(s,J,mx):
    ans=np.zeros(len(J))
    for a,q in enumerate(Q):
        I=np.flatnonzero(mx>=q)
        if not len(I):continue
        B=np.zeros((len(I),q-1))
        B[:,0]=1
        for i,k in enumerate(s):
            f=hist[a,k,J[I,i],:q-1]
            Y=B*f[:,0,None]
            for t in range(1,q-1):
                if f[:,t].any():Y[:,t:]+=B[:,:-t]*f[:,t,None]
            B=Y
        ans[I]+=B.sum(axis=1)
    return ans

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint16_t;
struct Pat{array<int,9> j{};int odd=0;};
struct D{int cost; U shape,im;};
static const U *T,*S,*st,*add;
static const unsigned char *allow;
static int m,nj,hh,idx[9],sel[9],sol[9],anchor[9],minimum[10];
static long long *N;
static vector<D> dom[9];
static vector<Pat> P;
static U plusset(U a,U b){
    if(a==65535||b==65535)return 65535;
    if(__builtin_popcount(a)>__builtin_popcount(b))swap(a,b);
    U c=0;
    while(a && c!=65535){int i=__builtin_ctz(a);a&=a-1;c|=T[65536*i+b];}
    return c;
}
struct Constraint {array<int,9> j{};int odd=0;U f=0;};
static vector<Constraint> cons;
static int mul[4][16];
static bool place(){
    const int domain=1<<(2*(m-1));
    int low[9]={},xorval[512],target[512];
    int nb=1<<(m-1);
    for(int u=0;u<domain;u++){
        for(int i=1;i<m;i++){int b=(u>>(2*(i-1)))&3;low[i]=(b&1)+4*(b>>1);}
        fill(target,target+nb,15);
        target[0]=1;bool ok=true;
        for(auto &c:cons){
            int b=0;
            for(int i=1;i<m;i++)b=add[16*b+mul[c.j[i]][low[i]]];
            if(!(target[c.odd]&=allow[65536*b+c.f])){ok=false;break;}
        }
        if(!ok)continue;
        N[4]++;
        vector<int> groups;
        for(int t=1;t<nb;t++)if(target[t]!=15)groups.push_back(t);
        for(int v=0;v<domain;v++){
            xorval[0]=0;
            for(int t=1;t<nb;t++)xorval[t]=xorval[t&(t-1)]^((v>>(2*__builtin_ctz((unsigned)t)))&3);
            bool works=true;
            for(int t:groups)if(!(target[t]&(1<<xorval[t]))){works=false;break;}
            if(works){
                sol[0]=0;
                for(int i=1;i<m;i++){int b=(v>>(2*(i-1)))&3;sol[i]=low[i]+2*(b&1)+8*(b>>1);}
                return true;
            }
        }
    }
    return false;
}
static bool leaf(){
    N[1]++;
    cons.clear();
    for(auto &p:P){
        U x=1;
        for(int i=0;i<m;i++){
            x=plusset(x,S[17*sel[i]+p.j[i]]);
            if(x==65535)return false;
        }
        Constraint c;c.f=x;c.odd=p.odd;
        for(int i=0;i<m;i++)c.j[i]=p.j[i]&3;
        cons.push_back(c);
    }
    N[2]++;
    // Merge constraints with exactly the same coefficient vector, omitting
    // the globally fixed translation. The stored sets forbid -sum(j_i*t_i).
    sort(cons.begin(),cons.end(),[](auto&a,auto&b){return lexicographical_compare(a.j.begin()+1,a.j.end(),b.j.begin()+1,b.j.end());});
    int k=0;
    for(int i=0;i<(int)cons.size();i++){
        if(k && equal(cons[k-1].j.begin()+1,cons[k-1].j.end(),cons[i].j.begin()+1)){
            cons[k-1].f|=cons[i].f;
            if(cons[k-1].f==65535)return false;
        }else cons[k++]=cons[i];
    }
    cons.resize(k);
    sort(cons.begin(),cons.end(),[](auto&a,auto&b){return __builtin_popcount(a.f)>__builtin_popcount(b.f);});
    N[3]++;
    return place();
}
static bool dfs(int depth,int budget,U im){
    if(depth==m)return leaf();
    int i=idx[depth];
    for(auto d:dom[i]){
        if(d.cost+minimum[depth+1]>budget)break;
        U x=plusset(im,d.im);
        if(st[x]!=hh)continue;
        sel[i]=d.shape;
        if(dfs(depth+1,budget-d.cost,x))return true;
    }
    return false;
}
extern "C" int run(int mm,int n,const unsigned char*js,const int*anc,int h,const U*fillh,
 const U*cl,const int*offs,const int*s,const U*tt,const U*ss,const U*st0,const U*ad,
 const unsigned char*al,long long*nn,int*answer){
    m=mm;nj=n;hh=h;T=tt;S=ss;st=st0;add=ad;allow=al;N=nn;
    P.assign(n,Pat{});
    for(int k=0;k<n;k++)for(int i=0;i<m;i++){
        int j=P[k].j[i]=js[k*m+i];
        if(i)P[k].odd|=(j%2)<<(i-1);
    }
    for(int b=0;b<16;b++)for(int k=1;k<4;k++)mul[k][b]=add[16*mul[k-1][b]+b];
    int budget=16/__builtin_popcount((unsigned)h)-2;
    for(int i=0;i<m;i++){
        idx[i]=i;dom[i].clear();
        for(int p=offs[s[i]];p<offs[s[i]+1];p++){
            U a=cl[p],x=fillh[S[17*a+anc[i]]];
            if(st[x]!=h)continue;
            int c=__builtin_popcount(x)/__builtin_popcount((unsigned)h)-1;
            if(c<=budget)dom[i].push_back({c,a,x});
        }
        if(dom[i].empty())return 0;
        sort(dom[i].begin(),dom[i].end(),[](auto&a,auto&b){return a.cost<b.cost;});
    }
    sort(idx,idx+m,[](int i,int j){return dom[i].size()<dom[j].size();});
    minimum[m]=0;
    for(int i=m-1;i>=0;i--)minimum[i]=minimum[i+1]+dom[idx[i]][0].cost;
    if(minimum[0]>budget)return 0;
    N[0]++;
    bool found=dfs(0,budget,h);
    if(found)for(int i=0;i<m;i++){answer[2*i]=sel[i];answer[2*i+1]=sol[i];}
    return found;
}
'''
cl=np.concatenate(classes)
offs=np.cumsum([0]+list(map(len,classes)),dtype=np.int32)
def certify(s,r,answer):
    A=[]
    for i,mask,shift in zip(r,answer[::2],answer[1::2]):
        for a in range(16):
            if (int(T[shift,mask])>>a)&1:
                A.append(((4*(int(i)%3)+9*(a%4))%12,(4*(int(i)//3)+9*(a//4))%12))
    assert len(set(A))==25
    D=np.zeros((13,12,12),dtype=np.int64);D[0,0,0]=1
    for x,y in A:
        for j in range(12,0,-1):D[j]+=np.roll(D[j-1],(x,y),(0,1))
    print("CANDIDATE",A,"independent D12(0)",int(D[12,0,0]),flush=True)
    assert D[12,0,0]==0

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"f.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"f.cpp"),"-o",str(path/"f.so")],check=True)
    lib=ct.CDLL(str(path/"f.so"))
    ptr=ct.c_void_p
    lib.run.argtypes=[ct.c_int,ct.c_int,ptr,ptr,ct.c_int]+[ptr]*12
    lib.run.restype=ct.c_int
    start=time.monotonic()
    jobs=[]
    for m in (5,6):
        for s in parts(25,8,m):
            L=np.array(s,dtype=np.int32)
            rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
            J=patterns(s)
            C=sum(O[k,J[:,i]] for i,k in enumerate(s))
            mx=np.max(np.where(C<Q-1,Q,0),axis=1)
            fixed=np.all((J%4==0)&z[L[None,:],J],axis=1)
            valid=((rows%3 @ J.T)%3==0)&((rows//3 @ J.T)%3==0)
            use=~valid[:,(mx<=2)|fixed].any(axis=1)
            if not use.any():continue
            score=anchor_bounds(s,J,mx)
            order=np.argsort(score,kind="stable")
            for r,v in zip(rows[use],valid[use]):
                ix=order[v[order]]
                h=ix[0]
                jobs.append((m,float(score[h]),s,tuple(map(int,r)),np.ascontiguousarray(J[h],dtype=np.int32),
                             np.ascontiguousarray(J[ix],dtype=np.uint8),int(mx[h])))
    print("unanchored work by support, and quantiles of anchor tuple upper bounds:",flush=True)
    for m in (5,6):
        b=[g[1] for g in jobs if g[0]==m]
        print(m,len(b),np.quantile(b,[0,.5,.9,1]).tolist(),flush=True)
    jobs.sort(key=lambda g:(g[0],g[1]))
    nums=Counter();tot=Counter();peak=Counter()
    for m,score,s,r,anc,js,mx in jobs:
        if time.monotonic()-start>225 or score>2e7:continue
        L=np.array(s,dtype=np.int32)
        out=np.zeros(5,dtype=np.int64);ans=np.zeros(2*m,dtype=np.int32)
        for h,q,fillh in zip(H,Q,sat):
            if q>mx:continue
            live=lib.run(m,len(js),js.ctypes.data,anc.ctypes.data,h,fillh.ctypes.data,
                         cl.ctypes.data,offs.ctypes.data,L.ctypes.data,T.ctypes.data,S.ctypes.data,
                         stab.ctypes.data,add.ctypes.data,allow.ctypes.data,out.ctypes.data,ans.ctypes.data)
            if live:
                certify(s,r,ans)
                raise SystemExit
        nums[m]+=1
        for i,n in enumerate(out):tot[m,i]+=int(n)
        peak[m]=max(peak[m],score)
        if nums[m] in (122,500,1000,1472):
            print("checkpoint",m,nums[m],[tot[m,i] for i in range(5)],round(time.monotonic()-start,1),flush=True)
    print("completed profiles, viable subgroup branches, projected-anchor shape leaves, no full S_j, after merging, consistent low assignments, max completed score")
    for m in (5,6):
        print(m,nums[m],[tot[m,i] for i in range(5)],peak[m])
```
