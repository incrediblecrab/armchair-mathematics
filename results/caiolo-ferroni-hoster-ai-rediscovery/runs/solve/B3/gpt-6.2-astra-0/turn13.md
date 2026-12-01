```python
from math import comb, log
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np, sympy as sp, time

# Duals of paving matroids.  Use the numbers b_h of nontrivial hyperplanes
# of size h. H* is affine-linear in these numbers. Try to certify an entire
# outer polytope by exhibiting equal alternating signs at rational arguments.
@cache
def aug(d,k): # circuit of size d (or none, d=0), plus k coloops
    r=max(0,d-1)+k
    if not r:return (1,)
    p=[0]*(r+1)
    def term(e,j,w):
        t=r-max(0,e-1)-j
        if not t:return
        m=w*(-1)**(t+1)
        for i,b in enumerate(aug(e,j)):
            z=m*b
            for l in range(i,i+t+1):p[l]+=z
    for j in range(k+1):
        m=comb(k,j)
        term(d,j,m)
        for a in range(d-1):term(0,j+a,m*comb(d,a))
    return tuple(p)

@cache
def term(r,d,k):
    t=r-max(0,d-1)-k
    assert t>0
    p=[0]*r;g=[]
    for i,b in enumerate(aug(d,k)):
        for l in range(i,i+t):p[l]+=(-1)**(t+1)*b
    for i in range((r+1)//2):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    # Individual signed summands aren't necessarily palindromic. The
    # extraction is linear on the lower half regardless.
    return g
def data(n,s):
    r=n-s;m=(r+1)//2
    P=[sum(comb(n,k)*term(r,0,k)[i] for k in range(r)) for i in range(m)]
    A={}
    for h in range(s,n-1):
        v=[0]*m
        for c in range(s,h+1):
            z=comb(h,c)
            U=term(r,n-h,h-c)
            V=term(r,0,n-c-1)
            W=term(r,0,n-c) if c>s else [0]*m
            for i in range(m):v[i]+=z*(U[i]-(n-h)*V[i]-W[i])
        A[h]=v
    return P,A
def signat(g,p,q):
    b=g[-1]; k=q
    for a in g[-2::-1]:
        b=a*k-b*p;k*=q
    return b
def cuts(gs):
    m=len(gs[0])-1
    lower=np.zeros(m);upper=np.full(m,np.inf)
    for g in gs:
        if min(g)<=0:return False
        ls=np.array(list(map(log,g)));v=(ls[0]-ls[-1])/m
        roots=np.roots(np.exp(ls-ls[0]+np.arange(m+1)*v)[::-1])
        if max(abs(x.imag/x) for x in roots)>1e-6:return False
        rt=np.sort(np.abs(roots)*np.exp(v))
        lower=np.maximum(lower,rt)
        upper[:-1]=np.minimum(upper[:-1],rt[1:])
    if any(lower>=upper):return False
    for i,(l,u) in enumerate(zip(lower,upper)):
        p,q=Fraction(float(2*l+1 if np.isinf(u) else np.sqrt(l*u))).as_integer_ratio()
        if any(signat(g,p,q)*(-1)**(i+1)<=0 for g in gs):return False
    return True
def sturm(g):
    X=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],X).sqf_part()
    return p.count_roots(-sp.oo,0)==p.degree()
start=time.monotonic();failed=[];checked=0;last=0
for n in range(7,44):
    f0=len(failed)
    for s in range(2,n-4):
        P,A=data(n,s);w={h:comb(h,s-1) for h in A}
        for h in A:
            base=[a+b for a,b in zip(P,A[h])]
            if not cuts([base]) and not sturm(base):
                print("FOUND one hyperplane",n,s,h,base,flush=True);raise SystemExit
            budget=comb(n,s-1)-w[h]
            gs=[base]
            for j in range(s,min(h,n+s-2-h)+1):
                gs.append([w[j]*a+budget*b for a,b in zip(base,A[j])])
            checked+=1
            if not cuts(gs):
                failed.append((n,s,h))
                # Try two actual exceptional blocks and a sunflower packing
                # on a fixed core of size s-2.
                candidates=[(j,(n-h)//(j-s+2)) for j in range(s,min(h,n+s-2-h)+1)]
                for j,k in candidates:
                    g=[a+k*b for a,b in zip(base,A[j])]
                    if k and not cuts([g]) and not sturm(g):
                        print("FOUND sunflower",n,s,h,j,k,g,flush=True);raise SystemExit
    last=n
    if time.monotonic()-start>215:break
print("complete through n =",last,"outer polytopes",checked,"unresolved",len(failed),
      "first unresolved",failed[:12])
```

