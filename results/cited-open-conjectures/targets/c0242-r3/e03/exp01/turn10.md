```python
from math import isqrt, log2
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import ctypes as ct
import numpy as np
import sympy as sp

NS=(8226,8227,8228,8194,8229,8196,8206,8207,8246)
clock=monotonic()
stop=clock+270

# If t is the largest nonzero D-index, try to isolate it by a linear
# combination of the very same two integer moments used in the center sieve.
def terminal(n):
    j=1-n%2
    b=1; A=[0]; B=[0]; first=None
    for t in range((n+1)//2):
        x=n-2*t
        w=b*x**j
        ok=False
        for a in range(1,10):
            c=(x+2*a)**2
            s=max(0,t-a+1)
            tail=B[s]-c*A[s] + c*(A[t]-A[s])-(B[t]-B[s])
            assert tail>=0
            if (c-x*x)*w>tail: ok=True; break
        if not ok: first=t; break
        A.append(A[-1]+w); B.append(B[-1]+w*x*x)
        b=b*(n-t)//(t+1)
    return first

for n in NS:
    t=terminal(n)
    print("integer terminal certificate",n,": all largest nonzero indices 0..",t-1,
          "impossible; sufficient central zero start <=",t,flush=True)

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <vector>
using I=int64_t;
struct S {
 int m; I Q,E,lim,nodes=0,hits=0;
 const I *B,*o,*U,*Z,*e,*w,*cut;
 I* diff; std::vector<I> z,t,x;
 bool go(int i,I R){
  if(++nodes>lim) return false;
  if(i<0){
   std::copy(o,o+m,x.begin());
   for(int j=0;j<m;j++) if(z[j]) for(int k=0;k<m;k++) x[k]+=z[j]*B[j*m+k];
   for(I a:x) if(a < -1 || a>1) return true;
   hits++;
   for(int k=0;k<m;k++) diff[k]|=(x[k]!=o[k]);
   return true;
  }
  I a=-t[i],v0=a/Q-(a%Q<0);
  for(int s:{-1,1}){
   I v=s<0?std::min(v0,Z[i]):std::max(v0+1,-Z[i]);
   for(;v>=-Z[i]&&v<=Z[i];v+=s){
    I b=std::max<I>(0,std::llabs(t[i]+Q*v)-e[i]);
    if(b>cut[i]) break;
    I cost=b*b*w[i]/(Q*Q);
    if(cost>R) break;
    z[i]=v;
    if(v) for(int j=0;j<i;j++) t[j]+=v*U[i*m+j];
    if(!go(i-1,R-cost)) return false;
    if(v) for(int j=0;j<i;j++) t[j]-=v*U[i*m+j];
   }
  }
  return true;
 }
};
extern "C" int en(int m,I Q,I E,I lim,const I* B,const I* o,const I* U,
 const I* Z,const I* eps,const I* w,const I* cut,const I* t,I* diff,I* stats){
 S s{m,Q,E,lim,0,0,B,o,U,Z,eps,w,cut,diff,std::vector<I>(m),
     std::vector<I>(t,t+m),std::vector<I>(m)};
 bool ok=s.go(m-1,m*E); stats[0]=s.nodes;stats[1]=s.hits;return ok;
}
'''
def kernel(V,O,lib):
    m=len(O[0]); B=[[int(i==j) for j in range(m)] for i in range(m)]; det=1
    for p,w in V:
        a=[sum(x*y for x,y in zip(row,w))%p for row in B]
        active=[i for i in range(m) if a[i]]
        if not active: continue
        i=min(active,key=lambda i:sum(x*x for x in B[i]))
        t=pow(a[i],-1,p)
        for j in active:
            if j!=i:
                c=(a[j]*t+p//2)%p-p//2
                B[j]=[x-c*y for x,y in zip(B[j],B[i])]
        B[i]=[p*x for x in B[i]];det*=p
    A=sp.Matrix(B).lll(delta=sp.Rational(99,100))
    assert abs(int(A.det(method="domain-ge")))==det
    B=[[int(x) for x in row] for row in A.tolist()]
    assert all(not sum(x*y for x,y in zip(row,v))%p for row in B for p,v in V)
    inv,den=A.to_DM().inv_den()
    inv=[[int(x) for x in row] for row in inv.to_Matrix().tolist()]
    Z=[2*sum(abs(r[i]) for r in inv)//abs(int(den)) for i in range(m)]
    A=B+O; N=len(A); G=[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    d=[1]; U=[[0]*m for row in A]
    for k in range(m):
        pv=G[k][k]; assert pv>0
        for i in range(k+1,N): U[i][k]=G[i][k]
        for i in range(k+1,N):
            for j in range(k+1,i+1):
                G[i][j]=(G[i][j]*pv-G[i][k]*G[j][k])//d[-1]
        d.append(pv)
    Q,E=1<<18,1<<15
    U=[[(2*Q*t+d[j+1])//(2*d[j+1]) for j,t in enumerate(row)] for row in U]
    w=[E*d[i+1]//d[i] for i in range(m)]
    assert min(w)>0
    eps=[(2+sum(Z[i+1:]))//2 for i in range(m)]
    cut=[isqrt(((m*E+1)*Q*Q-1)//v) for v in w]
    assert all(c*c*v<2**63 for c,v in zip(cut,w))
    assert all(max(abs(u[i]) for u in U[m:])+Q*Z[i]+
               sum(Z[j]*abs(U[j][i]) for j in range(i+1,m))<2**62 for i in range(m))
    assert all(1+sum(Z[j]*abs(B[j][i]) for j in range(m))<2**62 for i in range(m))
    def arr(x):return np.ascontiguousarray(x,dtype=np.int64)
    B,U0,Z,eps,w,cut=map(arr,(B,U[:m],Z,eps,w,cut))
    results=[]
    for i,o in enumerate(O):
        diff=np.zeros(m,np.int64); stats=np.zeros(2,np.int64)
        ok=lib(m,Q,E,120000000,B,arr(o),U0,Z,eps,w,cut,arr(U[m+i]),diff,stats)
        results.append((bool(ok),int(stats[1]),int(stats[0]),
                        int(np.flatnonzero(diff)[0]) if diff.any() else m))
        if not ok or monotonic()>stop: break
    return results

def bridge(n,base,ps,lib):
    H=n-base
    I=list(range(H+1,n-ps[-1]+1))
    m=len(I); j=1-n%2; V=[]
    for p in ps:
        h=n-p; b=1; a=[]; aa=[]
        full=[0,0,0,0]
        for k in range(h+1):
            x=2*k-n
            v=b*pow(x,j,p)%p; w=v*x*x%p
            full[0]+=v;full[1]+=w
            full[2]+=(1-2*(k%2))*v;full[3]+=(1-2*(k%2))*w
            if k>H: a.append(v); aa.append(w)
            if k<h: b=-b*(h-k)*pow(k+1,-1,p)%p
        assert full[0]%p==full[1]%p==0
        if not n%2: assert full[2]%p==full[3]%p==0
        V.extend([(p,a+[0]*(m-len(a))),(p,aa+[0]*(m-len(aa)))])
    O=[[0]*m]
    if n not in (8194,8246): O.append([1]*m)
    if n%2==0: O.append([1-2*(k%2) for k in I])
    res=kernel(V,O,lib)
    complete=len(res)==len(O) and all(t[0] for t in res)
    print("bridge",n,"from",H,"primes",ps,"m",m,
          "(complete,hits,nodes,forced prefix length)",res,
          "certified through",H+min(t[3] for t in res) if complete else H,
          "elapsed",round(monotonic()-clock,1),flush=True)
    return complete and all(t[3]==m for t in res)

def main():
    with TemporaryDirectory() as td:
        path=Path(td)
        (path/"s.cpp").write_text(cpp)
        run(["c++","-O3","-shared","-fPIC","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s.so")],check=True)
        lib=ct.CDLL(str(path/"s.so")).en
        ptr=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
        lib.argtypes=[ct.c_int]+[ct.c_int64]*3+[ptr]*10
        lib.restype=ct.c_int
        base=6947
        pr=list(reversed(list(map(int,sp.primerange(base-60,base)))))
        choices=[]
        for i,p in enumerate(pr):
            m=base-p
            bits=sum(2*log2(q) for q in pr[:i+1])
            if bits>=1.68*m:
                # Favor high-density obstructions bridged with few dimensions.
                choices.append(((m/40)**5*2**(max(0,2.1*m-bits)/5),pr[:i+1]))
        print("batch ranking",[(round(cost,2),ps) for cost,ps in sorted(choices)],flush=True)
        for n in NS:
            if monotonic()>stop:break
            for _,ps in sorted(choices):
                if bridge(n,base,ps,lib) or monotonic()>stop:break
main()
```
