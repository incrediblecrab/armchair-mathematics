```python
# Generalized parallel connections: take the union of projective subspaces
# with a common core, with all petals independent modulo the core. For a
# common point, different petals may have different field orders.
import itertools, math, numpy as np, sympy as sp, time
from functools import lru_cache
from math import comb
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def D(c,ps,qs):
    return (qs[0]**comb(c,2))*math.prod(q**(c*p+comb(p,2)) for q,p in zip(qs,ps))
@lru_cache(None)
def H(c,ps,qs):
    R=c+sum(ps)
    if R<=1:return (1,)
    diff=[0]*(R+1)
    for d in range(c+1):
        for a in itertools.product(*(range(p+1) for p in ps)):
            k=R-d-sum(a)
            if k<2:continue
            rem=tuple(p-x for p,x in zip(ps,a))
            v=D(c-d,rem,qs)*Q(c,d,qs[0])*math.prod(Q(p,x,q)*q**((c-d)*x) for p,x,q in zip(ps,a,qs))
            for j,h in enumerate(H(d,a,qs)):diff[j+1]+=v*h;diff[j+k]-=v*h
    h=[];s=0
    for j in range(R):s+=diff[j];h.append(s)
    h[0]+=D(c,ps,qs)
    assert h==h[::-1]
    return tuple(h)
def gamma(h):
    r=len(h)-1;g=[]
    for i in range(r//2+1):g.append(h[i]-sum(c*comb(r-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)
def score(g):
    # Estimate roots in local variable scales given by adjacent coefficient ratios.
    from math import log,exp
    n=len(g)-1; ls=[log(v) for v in g]
    c=ls[-2]-ls[-1]
    v=[s+j*c for j,s in enumerate(ls)]; m=max(v)
    z=np.roots([exp(max(-745,t-m)) for t in reversed(v)])
    if len(z)!=n or any(w.real>=0 or abs(w.imag)>1e-6*abs(w.real) for w in z):return -1
    z=sorted(z.real);return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
cnt=0;best=(2,None)
for qs in [(q,q) for q in (2,4,16,128,4096)]+[(2,256),(8,256),(64,256),(256,4096)]:
    for c in range(0,8 if qs[0]==qs[1] else 2):
        for i,j in itertools.product(range(1,10),repeat=2):
            R=c+i+j
            if R<5 or R>19 or (qs[0]==qs[1] and i>j):continue
            g=gamma(H(c,(i,j),qs));s=score(g);cnt+=1
            if s<0:
                f=sp.Poly.from_list(list(g[::-1]),gens=sp.Symbol("x"))
                if sum(m for _,m in f.intervals())<f.degree():print("COUNTEREXAMPLE",c,i,j,qs,g,flush=True);raise SystemExit
            if 0<=s<best[0]:best=s,(c,i,j,qs)
print("checked",cnt,"closest",best)
```

