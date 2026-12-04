```python
import ctypes as ct
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic
import numpy as np
import sympy as sp

# Batch the three end-prefix primes across the 29-pair obstruction.
# Enumerate each projected ternary coset with rigorous integer lower bounds.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <vector>
using I = int64_t;
struct Search {
  int m, cap; I Q,E,limit,nodes=0,hits=0;
  const I *B,*o,*U,*Z,*eps,*w,*cut;
  I *out;
  std::vector<I> z,t;
  bool go(int i,I R) {
    if (++nodes>limit) return false;
    if (i<0) {
      std::vector<I> x(o,o+m);
      for(int j=0;j<m;j++) if(z[j])
        for(int k=0;k<m;k++) x[k]+=z[j]*B[j*m+k];
      for(I b:x) if(b < -1 || b>1) return true;
      if(hits>=cap) return false;
      std::copy(x.begin(),x.end(),out+m*hits++);
      return true;
    }
    I a=-t[i],v0=a/Q-(a%Q<0);
    for(int dir:{-1,1}) {
      I v=dir<0 ? std::min(v0,Z[i]) : std::max(v0+1,-Z[i]);
      for(;v>=-Z[i] && v<=Z[i];v+=dir) {
        I b=std::max<I>(0,std::llabs(t[i]+Q*v)-eps[i]);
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
extern "C" int enumerate(int m,I Q,I E,I limit,int cap,const I* B,const I* o,
 const I* U,const I* Z,const I* eps,const I* w,const I* cut,const I* t,I* out,I* stats) {
  Search s{m,cap,Q,E,limit,0,0,B,o,U,Z,eps,w,cut,out,
           std::vector<I>(m),std::vector<I>(t,t+m)};
  bool ok=s.go(m-1,m*E); stats[0]=s.nodes;stats[1]=s.hits;return ok;
}
'''
ns=(8226,8227,8228,8194,8229,8196,8206,8207,8246)
ps=(7759,7757,7753)
Q,E=1<<18,1<<15
def basis(V,m):
    B=[[int(i==j) for j in range(m)] for i in range(m)]; det=1
    for p,v in V:
        a=[sum(x*y for x,y in zip(row,v))%p for row in B]
        active=[i for i in range(m) if a[i]]
        if not active: continue
        i=min(active,key=lambda i:sum(x*x for x in B[i]))
        t=pow(a[i],-1,p)
        for k in active:
            if k!=i:
                c=(a[k]*t+p//2)%p-p//2
                B[k]=[x-c*y for x,y in zip(B[k],B[i])]
        B[i]=[p*x for x in B[i]];det*=p
    A=sp.Matrix(B).lll(delta=sp.Rational(99,100))
    assert abs(int(A.det(method="domain-ge")))==det
    B=[[int(x) for x in row] for row in A.tolist()]
    assert all(not sum(x*y for x,y in zip(row,v))%p for row in B for p,v in V)
    inv,den=A.to_DM().inv_den()
    inv=[[int(x) for x in row] for row in inv.to_Matrix().tolist()]
    # z=(x-o) B^{-1}; this bound uses only |x_i-o_i|<=2.
    Z=[2*sum(abs(r[i]) for r in inv)//abs(int(den)) for i in range(m)]
    return B,Z

def gram(B,O):
    m=len(B); A=B+O
    G=[[sum(x*y for x,y in zip(v,u)) for u in A] for v in A]
    d=[1]; U=[[0]*m for v in A]
    for k in range(m):
        pivot=G[k][k]; assert pivot>0
        for i in range(k+1,len(A)): U[i][k]=G[i][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,i+1):
                G[i][j]=(G[i][j]*pivot-G[i][k]*G[j][k])//d[-1]
        d.append(pivot)
    # U entries are Q times Gram-Schmidt coefficients, rounded to nearest.
    for i in range(len(A)):
        U[i]=[(2*Q*t+d[j+1])//(2*d[j+1]) for j,t in enumerate(U[i])]
    return d,U

def enumerate_axis(V,O,lib):
    m=len(O[0]); B,Z=basis(V,m)
    d,U=gram(B,O)
    w=[E*d[i+1]//d[i] for i in range(m)]
    assert min(w)>0
    eps=[(2+sum(Z[i+1:]))//2 for i in range(m)]
    cut=[isqrt(((m*E+1)*Q*Q-1)//v) for v in w]
    assert all(c*c*v<2**63 for c,v in zip(cut,w))
    assert all(max(abs(u[i]) for u in U[m:])+Q*Z[i]+
               sum(Z[j]*abs(U[j][i]) for j in range(i+1,m))<2**62 for i in range(m))
    assert all(1+sum(Z[j]*abs(B[j][i]) for j in range(m))<2**62 for i in range(m))
    def arr(x): return np.ascontiguousarray(x,dtype=np.int64)
    B,U0,Z,eps,w,cut=map(arr,(B,U[:m],Z,eps,w,cut))
    results=[]
    for i,o in enumerate(O):
        out=np.empty((2000,m),np.int64); stats=np.zeros(2,np.int64)
        ok=lib(m,Q,E,220000000,2000,B,arr(o),U0,Z,eps,w,cut,arr(U[m+i]),out,stats)
        xs=out[:stats[1]]
        if ok:
            assert len(xs)>=1 and (xs==o).all(axis=1).any()
            for p,v in V:
                assert not np.any(((xs-o)@np.array(v,np.int64))%p)
        results.append((bool(ok),int(stats[1]),int(stats[0])))
    return results

def system(n,j,I):
    V=[]
    for p in ps:
        h=n-p
        b=[1]
        for u in range(h): b.append(-b[-1]*(h-u)*pow(u+1,-1,p)%p)
        for e in (j,j+2):
            V.append((p,[(b[k]*pow(2*k-n,e,p)%p if k<=h else 0) for k in I]))
    return V

def main():
    start=monotonic()
    with TemporaryDirectory() as td:
        src=Path(td)/"sphere.cpp"; so=Path(td)/"sphere.so"; src.write_text(cpp)
        run(["c++","-O3","-std=c++17","-shared","-fPIC",str(src),"-o",str(so)],check=True)
        lib=ct.CDLL(str(so)).enumerate
        ptr=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
        lib.argtypes=[ct.c_int,ct.c_int64,ct.c_int64,ct.c_int64,ct.c_int]+[ptr]*10
        lib.restype=ct.c_int
        for n in ns:
            if monotonic()-start>235: break
            I=list(range(n-7789+1,n-7753+1)); m=len(I)
            for sym in (False,True):
                j=(n%2) if sym else (1-n%2)
                O=[[0]*m]
                if sym or n not in (8194,8246): O.append([1]*m)
                if j==1: O.append([1-2*(k%2) for k in I])
                V=system(n,j,I)
                # The origin extends the old template, not an arbitrary homogeneous
                # solution. Verify its affine target on every entire prime support.
                for origin in O:
                    for p,_ in V[::2]:
                        h=n-p
                        b=1; total=[0,0]
                        for k in range(h+1):
                            v=(0 if not any(origin) else 1 if min(origin)==1 else 1-2*(k%2))
                            for a,e in enumerate((j,j+2)): total[a]+=b*v*pow(2*k-n,e,p)
                            if k<h: b=-b*(h-k)//(k+1)
                        assert all(t%p==0 for t in total)
                res=enumerate_axis(V,O,lib)
                print(n,"S" if sym else "D","end through",I[-1],
                      "(exhausted, #ternary, visited) by origin 0/constant/alternating as applicable:",
                      res,"elapsed",round(monotonic()-start,1),flush=True)
main()
```
