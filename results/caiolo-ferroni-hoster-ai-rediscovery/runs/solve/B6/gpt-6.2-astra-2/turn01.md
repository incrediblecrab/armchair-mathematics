```python
from math import comb
from fractions import Fraction
import sympy as sp
from functools import cache
# Intervals classified by rank when all proper flats of same rank have same type.
# beta complements via weighted flag counts for sets of cut ranks, then inclusion-exclusion.
from itertools import combinations
@cache
def stable_sets(r):
    return [s for k in range((r-1)//2+1) for s in combinations(range(1,r-1),k) if all(b>a+1 for a,b in zip(s,s[1:]))]
def gamma_from_cuts(r,cut):
    g=[0]*((r-1)//2+1)
    for s in stable_sets(r):
        g[len(s)]+=sum((-1)**(len(s)-k)*cut(t) for k in range(len(s)+1) for t in combinations(s,k))
    return g
@cache
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if k<0 or k>n: return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def gamma_rank_hom(r,N):  # N(i,j,k): number of k-rank flats between comparable fixed i,j
    @cache
    def mu(i,j):
        if i==j:return 1
        return -sum(N(i,j,k)*mu(i,k) for k in range(i,j))
    def cut(t):
        a=(0,)+t+(r,)
        v=1
        for i,j in zip(a,a[1:]):v*=N(i,r,j)*abs(mu(i,j))
        return v
    return gamma_from_cuts(r,cut)
def pg(r,q):
    return gamma_rank_hom(r,lambda i,j,k: gauss(j-i,k-i,q))
def ag(r,q):
    def N(i,j,k):
        if i==0 and k>0:return q**(j-k)*gauss(j-1,k-1,q)
        return gauss(j-i,k-i,q)
    return gamma_rank_hom(r,N)
for r in (5,6,7,9):
    for lab,f in [('pg',pg),('ag',ag)]:
        g=f(r,3)
        print(lab,r,[round(float(Fraction(n,g[0])),5) for n in g])
```
