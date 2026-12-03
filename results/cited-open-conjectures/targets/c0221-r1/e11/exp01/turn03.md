```python
import ctypes, subprocess, tempfile, time
from pathlib import Path
from array import array
from itertools import product, combinations
from functools import lru_cache
from math import comb, prod
import numpy as np

tmp = tempfile.TemporaryDirectory()
d = Path(tmp.name)
(d/"r.cpp").write_text(r'''
#include <algorithm>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
struct E{int j; unsigned x;};
constexpr unsigned p=65537;
static unsigned mul(unsigned x,unsigned y){return uint64_t(x)*y%p;}
extern "C" int rankp(int n,int m,const int*A,const int*J,const int*V){
 vector<int> perm(m);iota(perm.begin(),perm.end(),0);
 stable_sort(perm.begin(),perm.end(),[&](int i,int j){return A[i+1]-A[i]<A[j+1]-A[j];});
 vector<vector<E>> B(n);vector<unsigned>w(n);int r=0;
 for(int i:perm){
  int lo=n,hi=-1;
  for(int k=A[i];k<A[i+1];k++){int j=J[k];w[j]=V[k];lo=min(lo,j);hi=max(hi,j);}
  for(int j=lo;j<=hi;j++)if(w[j]){
   if(B[j].empty()){
    unsigned a=1;for(int z=0;z<16;z++)a=mul(mul(a,a),w[j]);
    for(int h=j;h<=hi;h++)if(w[h]){B[j].push_back({h,mul(a,w[h])});w[h]=0;}
    r++;break;
   }
   unsigned a=p-w[j];hi=max(hi,B[j].back().j);
   for(auto e:B[j]){unsigned x=w[e.j]+mul(a,e.x);w[e.j]=x>=p?x-p:x;}
  }
 }
 return r;
}
''')
subprocess.run(["g++","-O3","-shared","-fPIC",str(d/"r.cpp"),"-o",str(d/"r.so")],check=True)
rr=ctypes.CDLL(str(d/"r.so")).rankp
I=np.ctypeslib.ndpointer(np.int32,ndim=1,flags="C_CONTIGUOUS")
rr.argtypes=[ctypes.c_int,ctypes.c_int,I,I,I]
def rank(rows):
    a,b,c=array('i',[0]),array('i'),array('i')
    for v in rows:
        b.extend(v.keys()); c.extend(v.values()); a.append(len(b))
    return rr(1+max(b,default=-1),len(a)-1,*[np.frombuffer(i,np.int32) for i in (a,b,c)])

p=65537
rho=(0,1,4,6,9)
@lru_cache(None)
def comp(t,n):
    if t<0:return ()
    if n==1:return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comp(t-i,n-1))
@lru_cache(None)
def upto(t,n):return tuple(u for i in range(t+1) for u in comp(i,n))
@lru_cache(None)
def inc(u,j,k):return u[:j]+(u[j]+k,)+u[j+1:] if j<len(u) else u
def bad(u,b,c):return (u[0]==0 and b[0]+c[0]>0) or (u[1]==0 and b[1]+c[1]>1)
def add(v,i,a):
    x=(v.get(i,0)+a)%p
    if x:v[i]=x
    else:v.pop(i,None)
@lru_cache(None)
def expand(a):
    return [(b,(-1)**sum(b)*prod(comb(i,j) for i,j in zip(a,b)))
            for b in product(*(range(i+1) for i in a[:4]))]
def block(t,H,S,sg):
    def space(source):
        C=upto if source else comp
        keys=[(u,b,c) for u,b,c in product(C(t-int(source),5),C(H,4),C(S,4))
              if not sg or b<c or (b==c and sg==1)]
        return keys,{x:i for i,x in enumerate(keys)}
    D,di=space(True);T,ti=space(False)
    bd=[bad(*x) for x in D];bt=sum(bad(*x) for x in T)
    def put(v,idx,u,b,c,a):
        if sg:
            if b==c and sg<0:return
            if b>c:b,c,a=c,b,a*sg
        add(v,idx[u,b,c],a)
    def U(q):
        for u,b,c in D:
            k,h,s=t-sum(u),H-sum(b),S-sum(c)
            v={}
            for j in range(5 if h+s==0 else 4):
                put(v,ti,inc(u,j,k),inc(b,j,h),inc(c,j,s),1+q*(rho[j]+11*u[j]))
            yield v
    def marked(q):
        inv={u:pow(prod(1+q*(r+11*i) for r,i in zip(rho,u)),-1,p) for u in upto(t-1,5)}
        for a,z in product(comp(H,5),comp(S,5)):
            if sg and a>z:continue
            J=[j for j in range(5) if a[j]+z[j]==0]
            for v in upto(t-1-len(J),5):
                row={}
                for mask in range(1<<len(J)):
                    u=v
                    for i,j in enumerate(J):
                        if mask>>i&1:u=inc(u,j,1)
                    co=(-1)**mask.bit_count()*inv[u]
                    for b,x in expand(a):
                        for c,y in expand(z):put(row,di,u,b,c,co*x*y)
                if row:yield row
    def kos(q):
        slots=list(product(range(1,t),range(H+1),range(S+1)))
        for (k,h,s),(l,g,a) in combinations(slots,2):
            if k+l>t or h+g>H or s+a>S:continue
            for u,b,c in product(comp(t-k-l,5),comp(H-h-g,4),comp(S-s-a,4)):
                row={}
                for j in range(5):
                    w=1+q*(rho[j]+11*u[j])
                    if j<4 or g+a==0:put(row,di,inc(u,j,l),inc(b,j,g),inc(c,j,a),w)
                    if j<4 or h+s==0:put(row,di,inc(u,j,k),inc(b,j,h),inc(c,j,s),-w)
                put(row,di,u,b,c,-11*q*(l-k))
                if row:yield row,not bad(u,b,c)
    def pr(v):return {j:a for j,a in v.items() if bd[j]}
    tic=time.monotonic()
    out=[]
    for q in (0,1,7):
        M=list(marked(q));K=list(kos(q))
        PM=[pr(v) for v in M];PK=[pr(v) for v,ok in K if not ok]
        rm=rank(PM);rp=rank(PM+PK)
        if q==0:
            A=list(U(0));ur=rank(A);ul=rank(v for i,v in enumerate(A) if not bd[i])
            kr=rank(M+[v for v,ok in K])
            simple=rank(M+[v for v,ok in K if ok])-rm
            assert ur+kr==len(D) and ul==ur-sum(bd)+rp
            out=[len(D),sum(bd),len(T),bt,ur,kr,ul,len(T)-bt-ul,
                 len(D)-sum(bd)-ul-simple]
        out.extend((rm,rp))
    print(t,H,S,sg,":",*out,"sec",round(time.monotonic()-tic,2),flush=True)

print("t H S sign : source F target FT rankU rankMK rankLegal legalCoker simpleGap PM0 PR0 PM1 PR1 PM7 PR7",flush=True)
for t in (3,4,5):
    for H in range(3):
        for S in range(H+1):
            for sg in ((1,-1) if H==S else (0,)):
                block(t,H,S,sg)
```

