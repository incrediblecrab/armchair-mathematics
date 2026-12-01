```python
# Paving matroids: splitting the Mobius chain formula at its last step
# gives H(U_{r,n}) minus one H(U_{r,h}) per hyperplane of size h>=r.
# In particular, circuit-hyperplane relaxations change H by A_r.
# Test the classical modular-sum construction of stable sets in Johnson graphs.
from math import comb
from functools import lru_cache
import numpy as np
import sympy as sp
from collections import Counter

@lru_cache(None)
def E(r):
    if r<=1:return (1,)
    p=(0,)+E(r-1)+(0,)
    return tuple((j+1)*p[j+1]+(r-j)*p[j] for j in range(r))
@lru_cache(None)
def UG(r,n):
    h=[comb(n-1,r-1)]+[0]*(r-1)
    diff=[0]*(r+1)
    for j in range(r-1):
        m=comb(n,j)*comb(n-j-1,r-j-1)
        for i,v in enumerate(E(j)):diff[i+1]+=m*v;diff[i+r-j]-=m*v
    s=0
    for i in range(r):s+=diff[i];h[i]+=s
    assert h==h[::-1]
    g=[]
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)
def cert(g):
    n=len(g)-1
    z=np.roots([c/max(g) for c in g[::-1]])
    if all(w.real<0 and abs(w.imag)<1e-6*abs(w.real) for w in z):
        z=sorted(-w.real for w in z)
        for j,(u,v) in enumerate(zip(z,z[1:]),1):
            l,m=float((u+v)/2).as_integer_ratio()
            if sum(x*(-l)**i*m**(n-i) for i,x in enumerate(g))*(-1)**j<=0:break
        else:return True
    P=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return sum(e for _,e in P.intervals())==n
def ram(n,t):
    from math import gcd
    return sum(d*int(sp.mobius(n//d)) for d in sp.divisors(gcd(n,t)))
def counts(r,n):
    # Fourier inversion for number of r-subsets of Z/n with sum t.
    from math import gcd
    ds=sp.divisors(gcd(r,n))
    return set(sum(ram(d,t)*(-1)**(r+r//d)*comb(n//d,r//d) for d in ds)//n
               for t in sp.divisors(gcd(r,n)))
cnt=0; relax=0
for r in range(5,35):
    for n in list(range(r+1,2*r+1))+[3*r,5*r,r*r,1000,10007]:
        g=UG(r,n);e=UG(r,r)
        for m in counts(r,n):
            for l in set((m,m//2)):
                gg=[a-l*b for a,b in zip(g,e)]
                if not cert(gg):print("COUNTEREXAMPLE modular",r,n,l,"gamma",gg,flush=True);raise SystemExit
                cnt+=1
        for h in sorted(set((r,r+1,r+3,r+r//2,2*r,n-1))):
            if h>=n:continue
            # This packing bound need not be attainable. A hit is only
            # a lead until a compatible collection of hyperplanes is given.
            m=min(comb(n,k)//comb(h,k)*(comb(n-k,r-1-k)//comb(h-k,r-1-k))
                  for k in range(r))
            if 2*h>n+r-2:m=1
            eh=UG(r,h)
            for l in set((m,max(1,m//2))):
                gg=[a-l*b for a,b in zip(g,eh)]
                if min(gg)<=0 or not cert(gg):
                    print("packing lead",r,n,h,l,gg,flush=True);raise SystemExit
                relax+=1
    if r%5==0:print("rank",r,"checks",cnt,relax,flush=True)
print("passed",cnt,relax)
```
