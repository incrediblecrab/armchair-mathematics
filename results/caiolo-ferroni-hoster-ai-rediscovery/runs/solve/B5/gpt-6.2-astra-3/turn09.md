```python
# Use q-subspaces rather than subsets as paving blocks. Start with rank-r
# truncation of PG(n-1,q). Merge all (r-1)-spaces inside each selected
# m-space into one hyperplane. Two blocks can intersect in at most rank r-2.
# Lifted MRD codes give q^((n-m)(r-1)) such blocks when n>=2m, and any
# subcollection is allowed. These need not be paving as ordinary matroids.
import math, random, time
from functools import lru_cache
import numpy as np
import sympy as sp

@lru_cache(None)
def Q(n,j,q):
    if j<0 or j>n: return 0
    j=min(j,n-j)
    if j==0:return 1
    return Q(n-1,j-1,q)+q**j*Q(n-1,j,q)
@lru_cache(None)
def poly(n,d,q,aug):
    if d==0:return (1,)
    h=[0]*(d+int(aug))
    for j in range(d):
        v=Q(n,j,q)*q**math.comb(d-j,2)*Q(n-j-1,d-j-1,q)
        if not j:h[0]=v
        for i,c in enumerate(poly(j,j,q,False)):
            w=v*c
            for k in range(1,d-j+int(aug)):h[k+i]+=w
    assert h==h[::-1]
    return tuple(h)
@lru_cache(None)
def F(n,d,q):
    h=poly(n,d,q,True);g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(c*math.comb(d-2*i,j-i) for i,c in enumerate(g)))
    return tuple(g)
def gap(g):
    if min(g)<=0:return -2
    d=len(g)-1; a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    rt=np.roots([math.exp(y-max(u)) for y in u[::-1]])
    if any(v.imag for v in rt):return -1
    l=sorted(math.log(abs(v)) for v in rt)
    return min(y-x for x,y in zip(l,l[1:]))
rng=random.Random(9203);start=time.monotonic(); tests=0; best=(100,None)
for it in range(6000):
    r=rng.randrange(5,25);d=r-1
    q=rng.choice([2,3,7,31,257])
    m=r+rng.randrange(0,7); n=rng.choice([m+1,m+2,m+rng.randrange(3,10),2*m,2*m+3])
    small=F(d,d,q);big=F(m,d,q);allf=F(n,d,q)
    base=[Q(n,d,q)*a-b for a,b in zip(small,allf)]
    shift=[b-Q(m,d,q)*a for a,b in zip(small,big)]
    pack=q**((n-m)*d) if n>=2*m else 1
    for blocks in {0,1,pack,pack//2,pack*9//10,Q(n,d,q)//Q(m,d,q)}:
        # Last value may be just a packing bound, not realizable.
        g=[a+blocks*b for a,b in zip(base,shift)]
        s=gap(g);tests+=1
        if s<0:
            x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
            cert=[(v.degree(),v.count_roots(-sp.oo,0),e) for v,e in p.sqf_list()[1]]
            if any(de!=nr for de,nr,e in cert):
                print("HIT: r,q,m,n,blocks,explicit maximum",r,q,m,n,blocks,pack,
                      "gamma",g,"Sturm",cert,flush=True);raise SystemExit
        if 0<=s<best[0]:best=s,(r,q,m,n,blocks)
    if time.monotonic()-start>110:break
print("q-paving samples incl. packing bounds:",tests,"minimum gap:",best)
```
