```python
from cfh_search_helpers import *
from math import isqrt

def prime_power(q):
    for p in range(2,q+1):
        if all(p%d for d in range(2,isqrt(p)+1)):
            t=q
            while t%p==0:
                t//=p
            if t==1:
                return True
    return False

hits=[]
print("Rank-5 construction: d=4, b=1, n=8, all auxiliary fibers.",flush=True)
for q in range(2,65):
    if not prime_power(q):
        continue
    a=coalesced_alpha(q,4,1,q**4,n=8)
    g=dual_gamma(a,5)
    D=g[1]**2-4*g[0]*g[2]
    print("q =",q,"discriminant sign =",sp.sign(D),flush=True)
    if D<0:
        elements=(q**8-1)//(q-1)+q**4
        hits.append((elements,q,8,q**4,g))

print("\nVarying ambient dimension, q small:",flush=True)
for q in (2,3,4,5,7,8,9,11,13,16):
    for n in range(8,25):
        N=q**(n-4)
        a=coalesced_alpha(q,4,1,N,n=n)
        g=dual_gamma(a,5)
        D=g[1]**2-4*g[0]*g[2]
        if D<0:
            elements=(q**n-1)//(q-1)+N
            hits.append((elements,q,n,N,g))
            print("First failure q,n,N,elements =",q,n,N,elements,flush=True)
            break

best=min(hits)
print("\nSmallest ground set among checked parameters:",best[:4],flush=True)
_,q,n,N,g=best
a=coalesced_alpha(q,4,1,N,n=n)
p=from_gamma(g,4)
print("gamma =",g)
print("dual Chow polynomial =",p.as_expr())
print("gamma discriminant =",g[1]**2-4*g[0]*g[2])
print("flag f-vector =",sorted(a.items(),key=lambda z:(len(z[0]),z[0])))
print("ordinary discriminant =",sp.discriminant(p.as_expr(),x))
print("exact real-root count =",p.count_roots(-sp.oo,sp.oo))
```

