```python
import itertools as it
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from functools import lru_cache
from collections import Counter
import numpy as np

# Joint test of the three parity characters x, y, x+y of C4^2.
# For the single-character relaxation, keep ALL subgroup orientations
# relative to the chosen character. Axis-dependent minima are not interchangeable.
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
H=[h for h in range(1,65535,2) if h.bit_count() in (1,2,4,8)
   and all(T[i,h]==h for i in range(16) if h>>i&1)]
Q=np.array([16//h.bit_count() for h in H])
K=0x0f0f
pr=np.stack([sum(((V&c)!=0).astype(np.int16) for c in set(T[:,h].tolist())) for h in H])
kp=[pr[[i for i,h in enumerate(H) if h&K==h and h.bit_count()==8//q]].min(axis=0)
    for q in (8,4,2)]
outer=np.zeros((9,9,len(H)),dtype=np.int16)
z=np.zeros((9,9),dtype=bool)
align=np.zeros((45,9,len(H)),dtype=np.int32)
cap=np.full((45,9,2),-1,dtype=np.int32)
for k in range(1,9):
    I=V[pc==k]
    for j in range(k+1):
        col=S[I,j]
        outer[k,j]=pr[:,col].min(axis=1)-1
        z[k,j]=np.all(col&1)
    for r in range(k//2+1):
        a=5*k+r
        W=I[pc[I&(65535^K)]==r]
        for j in range(k+1):
            col=S[W,j]
            align[a,j]=pr[:,col].min(axis=1)-1
            for b,side in enumerate((K,65535^K)):
                x=col&side
                if np.any(x):
                    assert np.all(x)
                    cap[a,j,b]=sum((int(f[x].min())-1)<<(8*t) for t,f in enumerate(kp))
ix=[]
for h in range(len(H)):
    if not any(Q[h]==Q[i] and np.array_equal(align[:,:,i],align[:,:,h]) for i in ix):
        ix.append(h)
assert len(ix)<=8
pack=np.zeros((45,9),dtype=np.uint64)
bias=0
high=0
for t,h in enumerate(ix):
    pack |= align[:,:,h].astype(np.uint64) << (8*t)
    bias |= (129-int(Q[h]))<<(8*t)
    high |= 128<<(8*t)
print("subgroup indices after conditional-table deduplication:",Q[ix].tolist(),flush=True)

# sign[k,r,s,t] is a bitmask of possible parities of the three
# majority-side bits for a k-point fiber. Equal splits allow both labels.
sign=np.zeros((9,5,5,5),dtype=np.uint8)
for v in it.product(range(5),repeat=4):
    k=sum(v)
    if not 1<=k<=8:continue
    sums=[v[1]+v[3],v[2]+v[3],v[1]+v[2]]
    r=tuple(min(u,k-u) for u in sums)
    for b in it.product(range(2),repeat=3):
        if all((k-u if e else u)==a for u,e,a in zip(sums,b,r)):
            sign[(k,)+r] |= 1<<(sum(b)%2)

maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3
               for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
P=np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p=1<<i
    P[:,p:2*p]=P[:,:p]|(1<<maps[:,i:i+1])
@lru_cache(None)
def orientations(groups):
    out=[]
    def visit(k,free,stab,seq):
        if k==len(groups):
            out.append(seq)
            return
        seen=set()
        for I in it.combinations([i for i in range(9) if free>>i&1],groups[k]):
            h=sum(1<<i for i in I)
            if h in seen:continue
            orb=P[stab,h]
            seen.update(orb.tolist())
            visit(k+1,free^h,stab[orb==h],seq+I)
    visit(0,511,np.arange(432),())
    return np.array(out,dtype=np.int16)
def parts(left,top,slots):
    if not left:
        yield ()
    elif slots:
        for x in range(min(left,top),(left+slots-1)//slots-1,-1):
            for r in parts(left-x,x,slots-1):
                yield (x,)+r
@lru_cache(None)
def comp(m):
    return np.array([tuple(y-x-1 for x,y in zip((-1,)+c,c+(12+m-1,)))
                     for c in it.combinations(range(12+m-1),m-1)],dtype=np.int16)

src=r'''
#include <array>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
using U=uint64_t;
struct Pat{array<int,9> j{};int odd=0;};
struct Split{array<int,9> r{};array<int,11> base{};};
static bool eq(int*b,int v){
    while(v>1){
        int i=31-__builtin_clz((unsigned)v);
        if(!b[i]){b[i]=v;return true;}
        v^=b[i];
    }
    return v==0;
}
static bool full(int x){
    return ((x+121+(125<<8)+(127<<16))&0x808080)==0x808080;
}
extern "C" int run(int m,const int*s,int nj,const unsigned char*js,
 const U*A,U bias,U high,const int*C,const unsigned char*sign,long long*out){
    vector<Pat> pats(nj);
    for(int k=0;k<nj;k++)for(int i=0;i<m;i++){
        pats[k].j[i]=js[k*m+i];
        pats[k].odd|=(pats[k].j[i]%2)<<(i+1);
    }
    vector<Split> L;
    int choices=1;
    for(int i=0;i<m;i++)choices*=1+s[i]/2;
    for(int n=0;n<choices;n++){
        Split Z;int v=n,id[9];
        for(int i=0;i<m;i++){
            int t=v%(1+s[i]/2);v/=1+s[i]/2;
            Z.r[i]=t;id[i]=9*(5*s[i]+t);
        }
        bool ok=true;
        for(int k=0;k<nj;k++){
            const Pat &p=pats[k];
            int ix[9];U bound=bias;
            for(int i=0;i<m;i++){ix[i]=id[i]+p.j[i];bound+=A[ix[i]];}
            if((bound&high)==high){ok=false;break;}
            int sum=0,b0=0,nd=0,d[9];
            for(int i=0;i<m;i++){
                const int*c=C+2*ix[i];
                int b=(c[1]>=0 && (c[0]<0 || c[1]>c[0]));
                sum+=c[b];b0^=b;
                if(c[1-b]>=0)d[nd++]=c[1-b]-c[b];
            }
            int f=full(sum)?(1<<b0):0;
            for(int i=0;i<nd && !(f&(1<<(b0^1)));i++)
                if(full(sum+d[i]))f|=1<<(b0^1);
            if(nd>=2 && f!=3){
                int sums[512];sums[0]=sum;
                for(int i=0;i<nd && f!=3;i++){
                    int l=1<<i;
                    for(int j=0;j<l;j++){
                        int x=sums[l+j]=sums[j]+d[i];
                        if(full(x))f|=1<<(b0^1^__builtin_parity((unsigned)j));
                    }
                }
            }
            if(f==3 || (f && !eq(Z.base.data(),p.odd+(f==1)))){ok=false;break;}
        }
        if(ok)L.push_back(Z);
    }
    out[0]=choices;out[1]=L.size();
    // Global GL(2,2) permutes the three nonzero characters arbitrarily;
    // sort the three split vectors only as whole vectors, not within fibers.
    int N=L.size(),W=(N+63)/64;
    vector<U> allowed(m*25*W);
    for(int i=0;i<m;i++)for(int a=0;a<=s[i]/2;a++)for(int b=0;b<=s[i]/2;b++)
        for(int t=0;t<N;t++)
            if(sign[((s[i]*5+a)*5+b)*5+L[t].r[i]])
                allowed[((i*5+a)*5+b)*W+t/64]|=U(1)<<(t%64);
    for(int a=0;a<N;a++)for(int b=a;b<N;b++){
        const U*ls[9];
        for(int i=0;i<m;i++)ls[i]=&allowed[((i*5+L[a].r[i])*5+L[b].r[i])*W];
        for(int w=b/64;w<W;w++){
            U v=w==b/64 ? (~U(0)<<(b%64)) : ~U(0);
            for(int i=0;i<m && v;i++)v&=ls[i][w];
            while(v){
                int c=64*w+__builtin_ctzll(v);v&=v-1;out[2]++;
                // Variables x_i and y_i describe the side labels on two
                // axes. Introduce independent z_i on the third axis, then
                // impose the per-fiber equations x_i+y_i+z_i=sign_i.
                int base[30]={};bool ok=true;
                const Split*tr[3]={&L[a],&L[b],&L[c]};
                for(int d=0;d<3;d++)for(int h=1;h<=m;h++){
                    int e=tr[d]->base[h];
                    if(e)eq(base,((e&~1)<<(m*d))|(e&1));
                }
                for(int i=0;i<m && ok;i++){
                    int sg=sign[((s[i]*5+L[a].r[i])*5+L[b].r[i])*5+L[c].r[i]];
                    if(sg!=3)ok=eq(base,((1<<(i+1))*(1+(1<<m)+(1<<(2*m))))+(sg==2));
                }
                if(ok)return 1;
            }
        }
    }
    return 0;
}
'''
stats=Counter()
remaining=Counter()
examples=[]
with tempfile.TemporaryDirectory() as dirname:
    root=Path(dirname)
    (root/"a.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(root/"a.cpp"),"-o",str(root/"a.so")],check=True)
    lib=ct.CDLL(str(root/"a.so"))
    ptr=ct.c_void_p
    lib.run.argtypes=[ct.c_int,ptr,ct.c_int,ptr,ptr,ct.c_uint64,ct.c_uint64,ptr,ptr,ptr]
    lib.run.restype=ct.c_int
    for s in parts(25,8,9):
        m=len(s)
        L=np.array(s,dtype=np.int32)
        rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
        J=comp(m);J=J[np.all(J<=L,axis=1)]
        cost=sum(outer[k,J[:,i]] for i,k in enumerate(s))
        mx=np.max(np.where(cost<Q-1,Q,0),axis=1)
        fixed=np.all((J%4==0)&z[L[None,:],J],axis=1)
        valid=((rows%3 @ J.T)%3==0)&((rows//3 @ J.T)%3==0)
        keep=~valid[:,(mx<=2)|fixed].any(axis=1)
        score=np.sum(((J>0)&(J<L))*(1+L),axis=1)
        order=np.lexsort((-score,-cost[:,0],mx))
        for r,v in zip(rows[keep],valid[keep]):
            js=np.ascontiguousarray(J[order[v[order]]],dtype=np.uint8)
            out=np.zeros(3,dtype=np.int64)
            live=lib.run(m,L.ctypes.data,len(js),js.ctypes.data,pack.ctypes.data,bias,high,
                         cap.ctypes.data,sign.ctypes.data,out.ctypes.data)
            stats[m,"profiles"]+=1
            stats[m,"tested"]+=int(out[0])
            stats[m,"one_axis"]+=int(out[1])
            stats[m,"no_triple"]+=int(out[2]==0)
            stats[m,"excluded"]+=1-live
            if live:
                remaining[s[0]]+=1
                if len(examples)<8:examples.append((s,r.tolist(),int(out[1])))
assert sum(stats[m,"profiles"] for m in range(4,10))==12370
print("support: input profiles, split vectors tested, viable one-axis vectors, profiles with no compatible triple, total profiles excluded")
for m in range(4,10):
    print(m,[stats[m,k] for k in ("profiles","tested","one_axis","no_triple","excluded")])
print("unresolved by richest fiber",sorted(remaining.items()))
print("examples of unresolved profiles, not avoiding sets:",examples)
```
