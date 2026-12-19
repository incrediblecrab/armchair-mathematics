```python
from itertools import product, combinations
from functools import lru_cache
from math import gcd, comb, prod
from collections import defaultdict
from time import monotonic

@lru_cache(None)
def C(k,n):
    if k<0:return ()
    if n==1:return ((k,),)
    return tuple((i,)+u for i in range(k+1) for u in C(k-i,n-1))
@lru_cache(None)
def A(k,n):return tuple(u for i in range(k+1) for u in C(i,n))
@lru_cache(None)
def inc(u,j,k):return u[:j]+(u[j]+k,)+u[j+1:] if j<len(u) else u
def bad(u,b,c):return (not u[0] and b[0]+c[0]>0) or (not u[1] and b[1]+c[1]>1)
def add(v,i,x):
    x=v.get(i,0)+x
    if x:v[i]=x
    else:v.pop(i,None)
def rankQ(rows):
    B={}
    for v in sorted(rows,key=len):
        v=v.copy()
        while v:
            i=min(v)
            if i not in B:
                B[i]=v
                break
            w=B[i];a,b=v[i],w[i];g=gcd(a,b);a//=g;b//=g
            if b!=1:
                for j in v:v[j]*=b
            for j,x in w.items():add(v,j,-a*x)
            if v:
                g=gcd(*v.values())
                if g>1:
                    for j in v:v[j]//=g
    return len(B)
@lru_cache(None)
def expand(a):
    return [(b,(-1)**sum(b)*prod(comb(i,j) for i,j in zip(a,b)))
            for b in product(*(range(i+1) for i in a[:4]))]

# rankP returns an explicitly reproducible pivot minor (rows sorted stably by support).
import tempfile, ctypes, subprocess, numpy as np
from pathlib import Path
from array import array
tmp=tempfile.TemporaryDirectory()
d=Path(tmp.name)
(d/"m.cpp").write_text(r'''
#include <algorithm>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
struct E{int j; unsigned x;};
constexpr unsigned p=65537;
static unsigned mul(unsigned x,unsigned y){return uint64_t(x)*y%p;}
extern "C" int rr(int n,int m,const int*A,const int*J,const int*V,int*det){
 vector<int> perm(m);iota(perm.begin(),perm.end(),0);
 stable_sort(perm.begin(),perm.end(),[&](int i,int j){return A[i+1]-A[i]<A[j+1]-A[j];});
 vector<vector<E>> B(n);vector<unsigned>w(n);int r=0;unsigned v=1;
 for(int i:perm){
  int lo=n,hi=-1;
  for(int k=A[i];k<A[i+1];k++){int j=J[k];w[j]=V[k];lo=min(lo,j);hi=max(hi,j);}
  for(int j=lo;j<=hi;j++)if(w[j]){
   if(B[j].empty()){
    v=mul(v,w[j]);unsigned a=1;for(int z=0;z<16;z++)a=mul(mul(a,a),w[j]);
    for(int h=j;h<=hi;h++)if(w[h]){B[j].push_back({h,mul(a,w[h])});w[h]=0;}
    r++;break;
   }
   unsigned a=p-w[j];hi=max(hi,B[j].back().j);
   for(auto e:B[j]){unsigned x=w[e.j]+mul(a,e.x);w[e.j]=x>=p?x-p:x;}
  }
 }
 *det=v;return r;
}
''')
subprocess.run(["g++","-O3","-shared","-fPIC",str(d/"m.cpp"),"-o",str(d/"m.so")],check=True)
rr=ctypes.CDLL(str(d/"m.so")).rr
I=np.ctypeslib.ndpointer(np.int32,ndim=1,flags="C_CONTIGUOUS")
rr.argtypes=[ctypes.c_int,ctypes.c_int,I,I,I,I]
def rankP(rows):
    a,b,c=array('i',[0]),array('i'),array('i')
    for v in rows:
        for i,x in v.items():
            y=x%65537
            if y:b.append(i);c.append(y)
        a.append(len(b))
    det=np.zeros(1,np.int32)
    r=rr(1+max(b,default=-1),len(a)-1,*[np.frombuffer(i,np.int32) for i in (a,b,c)],det)
    return r,int(det[0])
def block(t,H,S,sg):
    def space(source):
        F=A if source else C
        D=[(u,b,c) for u,b,c in product(F(t-int(source),5),F(H,4),F(S,4))
           if not sg or b<c or (b==c and sg>0)]
        return D,{x:i for i,x in enumerate(D)}
    D,di=space(True);T,ti=space(False)
    bd=[bad(*x) for x in D]
    N=len(D)-sum(bd);nt=len(T)-sum(bad(*x) for x in T)
    def put(v,idx,u,b,c,x):
        if sg:
            if b==c and sg<0:return
            if b>c:b,c,x=c,b,x*sg
        add(v,idx[u,b,c],x)
    M=[]
    for a,z in product(C(H,5),C(S,5)):
        if sg and a>z:continue
        J=[j for j in range(5) if a[j]+z[j]==0]
        for v in A(t-1-len(J),5):
            row={}
            for mask in range(1<<len(J)):
                u=v
                for i,j in enumerate(J):
                    if mask>>i&1:u=inc(u,j,1)
                co=(-1)**mask.bit_count()
                for b,x in expand(a):
                    for c,y in expand(z):put(row,di,u,b,c,co*x*y)
            if row:M.append(row)
    K=[]
    for (k,h,s),(l,g,a) in combinations(product(range(1,t),range(H+1),range(S+1)),2):
        if k+l>t or h+g>H or s+a>S:continue
        for u,b,c in product(C(t-k-l,5),C(H-h-g,4),C(S-s-a,4)):
            if bad(u,b,c):continue
            row={}
            for j in range(5):
                if j<4 or g+a==0:put(row,di,inc(u,j,l),inc(b,j,g),inc(c,j,a),1)
                if j<4 or h+s==0:put(row,di,inc(u,j,k),inc(b,j,h),inc(c,j,s),-1)
            if row:
                assert not any(bd[i] for i in row)
                K.append(row)
    def legal():
        for u,b,c in D:
            if bad(u,b,c):continue
            k,h,s=t-sum(u),H-sum(b),S-sum(c)
            v={}
            for j in range(5 if h+s==0 else 4):
                put(v,ti,inc(u,j,k),inc(b,j,h),inc(c,j,s),1)
            assert not any(bad(*T[i]) for i in v)
            yield v
    pm=rankQ({i:x for i,x in v.items() if bd[i]} for v in M)
    (r,dr),(mk,dm)=rankP(legal()),rankP(M+K)
    gap=N-r-(mk-pm)
    assert gap==(4 if (t,H,S,sg)==(3,2,2,1) else 0)
    print(t,H,S,sg,":",N,nt,r,mk,pm,gap,dr,dm,flush=True)
    return N,nt,r
print("t H S sign : legalSource legalTarget minorRankU minorRank(M+Klegal) exactRankPM gap detU detMK",flush=True)
for t in (3,4,5):
    totals={s:np.zeros(3,dtype=np.int64) for s in (1,-1)}
    for H in range(3):
        for S in range(H+1):
            for sg in ((1,-1) if H==S else (0,)):
                x=block(t,H,S,sg)
                for sig in ((sg,) if sg else (1,-1)):totals[sig]+=x
    # Independent uncentered legal dimensions, including fixed sources/targets for row exchange.
    def raw(source,sg):
        F=A if source else C
        return sum(1 for u,b,c in product(F(t-int(source),5),F(2,5),F(2,5))
                   if (b<c or (sg==1 and b==c)) and not bad(u,b,c))
    for sg,(N,nt,r) in totals.items():
        assert (N,nt)==(raw(True,sg),raw(False,sg))
        print("actual weight",(16+11*t,2,2),"sign",sg,"legal source,target,rank,harmonic",
              int(N),int(nt),int(r),int(nt-r),flush=True)
```
