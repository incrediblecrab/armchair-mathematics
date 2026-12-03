```python
import ctypes as ct
import itertools as it
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from collections import Counter
import numpy as np

# Resolve the pure index-two branch by taking a SECOND anchor inside
# K=C4 x 2C4 after fixing the side bits. Its exact stabilizer can be
# any proper subgroup of K; do not identify their relative directions.
start=time.monotonic()
V=np.arange(65536,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
add=np.array([[(i+j)%4+4*((i//4+j//4)%4) for j in range(16)] for i in range(16)],dtype=np.uint16)
T=np.zeros((16,65536),dtype=np.uint16)
S=np.zeros((65536,17),dtype=np.uint16);S[:,0]=1
for i in range(16):
    p=1<<i
    T[:,p:2*p]=T[:,:p]|(np.uint16(1)<<add[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|T[i,S[:p,:-1]]
stab=np.sum((T==V)*((1<<np.arange(16,dtype=np.uint32))[:,None]),axis=0).astype(np.uint16)
K=0x0f0f
els=[i for i in range(16) if K>>i&1]
H=[h for h in range(1,K,2) if h&K==h and stab[h]==h]
Q=np.array([8//h.bit_count() for h in H])
print("K subgroups:",list(zip(H,Q.tolist())),flush=True)
cs=[V[(pc==k)&((V&K)==V)&(T[els].min(axis=0)==V)].astype(np.uint16) for k in range(5)]
cl=np.concatenate(cs)
off=np.cumsum([0]+list(map(len,cs)),dtype=np.int32)
fills=[np.bitwise_or.reduce(T[[b for b in els if h>>b&1]],axis=0) for h in H]
hist=np.zeros((len(H),5,5,8),dtype=np.int64)
for l,h in enumerate(H):
    for k in range(1,5):
        for j in range(k+1):
            im=fills[l][S[cs[k],j]]
            dx=pc[im]//h.bit_count()-1
            hist[l,k,j]=np.bincount(dx[stab[im]==h],minlength=8)

neg=[(-(i%4))%4+4*((-(i//4))%4) for i in range(16)]
negmask=np.zeros(65536,dtype=np.uint16)
for i in range(16):
    p=1<<i
    negmask[p:2*p]=negmask[:p]|(1<<neg[i])
allow=np.zeros((4,65536),dtype=np.uint8)
for b in range(4):
    for a,d in enumerate((0,2,8,10)):
        allow[b]|=((V&(1<<neg[add[b,d]]))==0).astype(np.uint8)<<a

maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3 for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
P=np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p=1<<i;P[:,p:2*p]=P[:,:p]|(1<<maps[:,i:i+1])
@lru_cache(None)
def orientations(g):
    out=[]
    def visit(k,free,sg,seq):
        if k==len(g):
            out.append(seq);return
        seen=set()
        for I in it.combinations([i for i in range(9) if free>>i&1],g[k]):
            h=sum(1<<i for i in I)
            if h in seen:continue
            u=P[sg,h];seen.update(u.tolist())
            visit(k+1,free^h,sg[u==h],seq+I)
    visit(0,511,np.arange(432),())
    return np.array(out,dtype=np.int16)
def parts(left,top,m):
    if not m:
        if not left:yield ()
        return
    for k in range(min(top,left-m+1),(left+m-1)//m-1,-1):
        for r in parts(left-k,k,m-1):yield (k,)+r
def patterns(s):
    out=[]
    def rec(i,left,j):
        if i==len(s):
            if not left:out.append(j)
            return
        for b in range(max(0,left-sum(s[i+1:])),min(s[i],left)+1):
            rec(i+1,left-b,j+(b,))
    rec(0,12,())
    return np.array(out,dtype=np.int16)
def upper(s,J):
    # This integer is only a work bound. Zero is also an exact exclusion.
    total=np.zeros(len(J),np.int64)
    for l,q in enumerate(Q):
        X=np.zeros((len(J),q-1),np.int64);X[:,0]=1
        for i,k in enumerate(s):
            f=hist[l,k,J[:,i],:q-1]
            Y=X*f[:,0,None]
            for t in range(1,q-1):
                Y[:,t:]+=X[:,:-t]*f[:,t,None]
            X=Y
        total+=X.sum(axis=1)
    return total

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <vector>
using namespace std;
using B=unsigned char;using U=uint16_t;
static const U *T,*S,*st,*ng,*cl;
static const int *off;
static const B *al;
extern "C" void init(const U*t,const U*s,const U*stab,const U*neg,const U*c,const int*o,const B*a){
 T=t;S=s;st=stab;ng=neg;cl=c;off=o;al=a;
}
const int K=0x0f0f;
static inline U plusset(U a,U b){
 if(a==K||b==K)return K;
 if(__builtin_popcount(a)>__builtin_popcount(b))swap(a,b);
 U x=0;while(a&&x!=K){int i=__builtin_ctz(a);a&=a-1;x|=T[65536*i+b];}
 return x;
}
struct P{array<B,9> j{};int key,odd,hi,base;bool neg;};
static int m,sel[9],sol[9],idx[9],mini[10],side;
struct D{int c,a,im;};
static vector<D> dom[9];
static vector<P> pats;
static int stamp,stamps[65536];
static U merged[65536];
static long long *N;
static auto deadline=chrono::steady_clock::now();
static bool eq(int*b,int v){
 while(v>1){
  int i=31-__builtin_clz((unsigned)v);
  if(!b[i]){b[i]=v;return true;}v^=b[i];
 }return !v;
}
template<class F>static bool solve(int d,int*b,int x,int i,F &f){
 if(i==d)return f(x);
 int v=b[i+1];
 if(v)return solve(d,b,x|(((v&1)^__builtin_parity((unsigned)((v>>1)&x)))<<i),i+1,f);
 return solve(d,b,x,i+1,f)||solve(d,b,x|(1<<i),i+1,f);
}
static bool leaf(){
 ++N[1];++stamp;vector<int> keys;
 for(int k=0;k<(int)pats.size();k++){
  auto&p=pats[k];U x=1;
  for(int i=0;i<m&&x!=K;i++)x=plusset(x,S[17*sel[i]+p.j[i]]);
  if(x==K)return false;
  x=T[65536*p.base+x];if(p.neg)x=ng[x];
  if(stamps[p.key]!=stamp){stamps[p.key]=stamp;merged[p.key]=0;keys.push_back(k);}
  U f=merged[p.key]|=x;
  U image=!p.key?1:(!p.odd?5:K);
  if((f&image)==image)return false;
 }
 ++N[2];int d=m-1,nb=1<<d;
 for(int lo=0;lo<nb;lo++){
  B target[256];fill(target,target+nb,15);target[0]=1;bool ok=true;
  for(int k:keys){
   auto&p=pats[k];
   int a=(__builtin_popcount((unsigned)(lo&p.odd))+2*__builtin_parity((unsigned)(lo&p.hi)))&3;
   if(!(target[p.odd]&=al[65536*a+merged[p.key]])){ok=false;break;}
  }
  if(!ok)continue;
  ++N[3];int base[18]={};vector<int> ex;
  for(int t=1;t<nb&&ok;t++){
   int f=target[t];if(f==15)continue;
   if(__builtin_popcount((unsigned)f)==3){ex.push_back(t);continue;}
   for(int c=1;c<4;c++){
    int vals=0;for(int a=0;a<4;a++)if(f>>a&1)vals|=1<<__builtin_parity((unsigned)(a&c));
    int lhs=((c&1)?t:0)|((c&2)?(t<<d):0);
    if(vals!=3 && !eq(base,(lhs<<1)|(vals==2))){ok=false;break;}
   }
  }
  if(!ok)continue;
  auto finish=[&](int w){
   for(int t:ex){
    int a=__builtin_parity((unsigned)(t&w))+2*__builtin_parity((unsigned)(t&(w>>d)));
    if(!(target[t]>>a&1))return false;
   }
   sol[0]=0;
   for(int i=1;i<m;i++)sol[i]=((lo>>(i-1))&1)+2*((w>>(i-1))&1)+
         4*((side>>i)&1)+8*((w>>(d+i-1))&1);
   return true;
  };
  if(solve(2*d,base,0,0,finish))return true;
 }
 return false;
}
static int dfs(int d,int budget,U im,int h){
 if((++N[4]&8191)==0 && chrono::steady_clock::now()>deadline)return -1;
 if(d==m)return leaf();
 int i=idx[d];
 for(auto&o:dom[i]){
  if(o.c+mini[d+1]>budget)break;
  U x=plusset(im,o.im);if(st[x]!=h)continue;
  sel[i]=o.a;int r=dfs(d+1,budget-o.c,x,h);if(r)return r;
 }return 0;
}
extern "C" int run(int mm,int n,const B*js,int bits,const int*s,int h,const U*fillh,
 long long*nums,int*answer,int millis){
 m=mm;N=nums;side=bits;pats.assign(n,P{});
 deadline=chrono::steady_clock::now()+chrono::milliseconds(millis);
 for(int k=0;k<n;k++){
  auto&p=pats[k];int a=0,b=0,y=0;
  for(int i=0;i<m;i++){
   int j=p.j[i]=js[k*m+i];y+=j*((bits>>i)&1);
   if(i){a|=(j&3)<<(2*i-2);b|=((-j)&3)<<(2*i-2);}
  }
  p.neg=b<a;p.key=min(a,b);p.base=4*(y&3);
  for(int i=1;i<m;i++){int j=(p.key>>(2*i-2))&3;p.odd|=(j&1)<<(i-1);p.hi|=(j>>1)<<(i-1);}
 }
 int budget=8/__builtin_popcount((unsigned)h)-2;
 for(int i=0;i<m;i++){
  idx[i]=i;dom[i].clear();
  for(int u=off[s[i]];u<off[s[i]+1];u++){
   int a=cl[u],im=fillh[S[17*a+js[i]]];
   if(st[im]!=h)continue;
   int c=__builtin_popcount((unsigned)im)/__builtin_popcount((unsigned)h)-1;
   if(c<=budget)dom[i].push_back({c,a,im});
  }
  if(dom[i].empty())return 0;
  sort(dom[i].begin(),dom[i].end(),[](auto&a,auto&b){return a.c<b.c;});
 }
 sort(idx,idx+m,[](int i,int j){return dom[i].size()<dom[j].size();});
 mini[m]=0;for(int i=m-1;i>=0;i--)mini[i]=mini[i+1]+dom[idx[i]][0].c;
 if(mini[0]>budget)return 0;
 ++N[0];int r=dfs(0,budget,h,h);
 if(r==1)for(int i=0;i<m;i++){answer[2*i]=sel[i];answer[2*i+1]=sol[i];}
 return r;
}
'''
def dp(r,ans):
    A=[((4*(int(i)%3)+9*(b%4))%12,(4*(int(i)//3)+9*(b//4))%12)
       for i,a,t in zip(r,ans[::2],ans[1::2]) for b in range(16) if int(T[t,a])>>b&1]
    assert len(A)==len(set(A))
    D=np.zeros((13,12,12),dtype=np.int64);D[0,0,0]=1
    for x,y in A:
        for j in range(12,0,-1):D[j]+=np.roll(D[j-1],(x,y),(0,1))
    return A,int(D[12,0,0])

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"f.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"f.cpp"),"-o",str(path/"f.so")],check=True)
    lib=ct.CDLL(str(path/"f.so"));p=ct.c_void_p;i=ct.c_int
    lib.init.argtypes=[p]*7;lib.init.restype=None
    lib.run.argtypes=[i,i,p,i,p,i,p,p,p,i];lib.run.restype=i
    lib.init(*[a.ctypes.data for a in (T,S,stab,negmask,cl,off,allow)])
    def search(s,r,bits,J,ms=1200):
        L=np.array(s,dtype=np.int32);m=len(s)
        js=np.ascontiguousarray(J,dtype=np.uint8)
        out=np.zeros(5,dtype=np.int64);ans=np.zeros(2*m,dtype=np.int32)
        for h,f in zip(H,fills):
            ret=lib.run(m,len(js),js.ctypes.data,bits,L.ctypes.data,h,f.ctypes.data,
                        out.ctypes.data,ans.ctypes.data,ms)
            if ret==1:
                A,v=dp(r,ans)
                print("placement",len(A),"direct D12(0)",v,A if len(A)==25 else "",flush=True)
                assert v==0
                return ret,out
            if ret<0:return ret,out
        return 0,out
    r=np.arange(6);s=(4,)*6
    J=patterns(s)
    J=J[(J@(r%3)%3==0)&(J@(r//3)%3==0)&(J@(r//3)%2==0)]
    J=J[np.argsort(upper(s,J),kind="stable")]
    assert search(s,r,56,J)[0]==1
    stats=Counter();examples=[]
    for m in (7,8,9):
        for s in parts(25,4,m):
            rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
            J=patterns(s);w=upper(s,J);order=np.argsort(w,kind="stable")
            J,w=J[order],w[order]
            side=np.arange(0,1<<m,2,dtype=np.int32)
            bits=((side[:,None]>>np.arange(m))&1).astype(np.int16)
            for r in rows:
                valid=(J@(r%3)%3==0)&(J@(r//3)%3==0)
                G=J[valid];score=w[valid]
                good=(bits@G.T)%2==0
                survive=np.flatnonzero(~good[:,score==0].any(axis=1))
                stats[m,"profiles"]+=1;stats[m,"side systems"]+=len(side)
                stats[m,"nontrivial profiles"]+=bool(len(survive))
                stuck=False
                for a in survive:
                    stats[m,"nontrivial sides"]+=1
                    if time.monotonic()-start>246:
                        stats[m,"not started"]+=1;stuck=True;continue
                    js=G[good[a]]
                    ret,out=search(s,r,int(side[a]),js)
                    if ret==1:raise SystemExit
                    if ret<0:
                        stats[m,"capped"]+=1;stuck=True
                        if len(examples)<10:examples.append((s,r.tolist(),int(side[a]),int(score[good[a]][0])))
                    else:
                        for k,b in enumerate(out):stats[m,k]+=int(b)
                stats[m,"fully resolved"]+=not stuck
        print("support",m,{k:stats[m,k] for k in ("profiles","side systems","nontrivial profiles",
                    "nontrivial sides","capped","not started","fully resolved")},
              "completed branches/leaves/unmerged-low-tests/joint-high-tests/nodes:",
              [stats[m,k] for k in range(5)],"elapsed",round(time.monotonic()-start,1),flush=True)
    print("first incomplete side systems",examples)
```
