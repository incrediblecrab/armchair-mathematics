```python
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
from math import comb, isqrt
from time import monotonic
from fractions import Fraction as Q
import sympy as sp
from sympy.external.gmpy import GROUND_TYPES

print("lattice backends", {s: bool(find_spec(s)) for s in
      ("fpylll", "flint", "cypari2", "gmpy2", "z3", "ortools", "numba")},
      {s:find_library(s) for s in ("fplll","flint","pari","ntl")},
      {s:which(s) for s in ("fplll","flatter","gp","sage")}, GROUND_TYPES, flush=True)

# Exact joint-prime lattice pilot. The only assumed zeros are at radii < a.
# Test whether any bit at radius a can be occupied, not whether the entire
# modular prefix has only the zero model.
def kernel(n,a,ps):
    end=n-min(ps)
    keys=[k for i in range(a,end+1) for k in (i,n-i) if k!=0]
    m=len(keys)
    B=[[int(i==j) for j in range(m)] for i in range(m)]
    for p in ps:
        h=n-p
        assert p>n//2 and h>=a
        weights=[0]*m
        for i,k in enumerate(keys):
            u=k%p
            if u<=h:
                weights[i]=(-1)**(u+k//p)*comb(h,u)%p
        C=[[sum(b*w*pow(k,j,p) for b,w,k in zip(row,weights,keys))%p
            for j in range(4)] for row in B]
        for j in range(4):
            t=next((i for i in range(m) if C[i][j]),None)
            if t is None: continue
            inv=pow(C[t][j],-1,p)
            for i in range(m):
                if i==t or C[i][j]==0: continue
                v=(C[i][j]*inv+p//2)%p-p//2
                B[i]=[x-v*y for x,y in zip(B[i],B[t])]
                C[i]=[(x-v*y)%p for x,y in zip(C[i],C[t])]
            B[t]=[p*x for x in B[t]]
            C[t]=[0]*4
    return keys,B

def exact_ball(B,keys,a,n,limit=25000):
    # Work in 2*x coordinates, center 1. Fraction-free Gram determinants
    # yield exact Gram-Schmidt centers and squared lengths.
    m=len(B)
    A=[[sum(x*y for x,y in zip(b,c)) for c in B]+[sum(b)] for b in B]
    ds=[1]
    for j in range(m):
        pivot=A[j][j]
        assert pivot>0
        for i in range(j+1,m):
            t=A[i][j]
            for k in range(j+1,m+1):
                A[i][k]=(pivot*A[i][k]-t*A[j][k])//ds[-1]
        ds.append(pivot)
    # A[j][i] records the numerator of mu[i,j] scaled by ds[j+1].
    z=[0]*m
    nodes=0
    active=[i for i,k in enumerate(keys) if min(k,n-k)==a]
    def walk(j,left):
        nonlocal nodes
        nodes+=1
        if nodes>limit: raise TimeoutError
        if j<0:
            x=[sum(v*b[i] for v,b in zip(z,B)) for i in range(m)]
            if all(w in (0,1) for w in x) and any(x[i] for i in active):
                return [k for k,w in zip(keys,x) if w]
            return None
        den=ds[j+1]
        num=A[j][m]-2*sum(z[k]*A[j][k] for k in range(j+1,m))
        s=isqrt(left.numerator*den*ds[j]//left.denominator)
        l=-((s-num)//(2*den))
        h=(num+s)//(2*den)
        for t in range(l,h+1):
            z[j]=t
            res=walk(j-1,left-Q((2*t*den-num)**2,den*ds[j]))
            if res is not None: return res
        return None
    try:
        witness=walk(m-1,Q(m))
        return ("excluded" if witness is None else "modular survivor",nodes,witness)
    except TimeoutError:
        return ("node limit",nodes,None)

n=8205
pr=[p for p in range(n//2+1,n+1) if sp.isprime(p)]
# Find a difficult prime gap well away from the zero-radius boundary.
i=next(i for i in reversed(range(2,len(pr)-1))
       if 120<n-pr[i+1]<1000 and pr[i+1]-pr[i]>=18 and pr[i]-pr[i-1]<=8)
a=n-pr[i+1]+1
for ps,skip in [([pr[i]],5),([pr[i],pr[i-1]],0)]:
    clock=monotonic()
    keys,B=kernel(n,a+skip,ps)
    print("pilot",n,a+skip,ps,"dim",len(B),"kernel seconds",
          round(monotonic()-clock,2),flush=True)
    red=sp.Matrix(B).lll(delta=Q(3,4)).tolist()
    red=[list(map(int,b)) for b in red]
    print("LLL seconds",round(monotonic()-clock,2),flush=True)
    print("ball",exact_ball(red,keys,a+skip,n),
          "total seconds",round(monotonic()-clock,2),flush=True)
```
