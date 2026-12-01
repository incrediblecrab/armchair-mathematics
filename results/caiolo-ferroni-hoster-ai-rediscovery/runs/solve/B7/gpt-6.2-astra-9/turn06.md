```python
import sympy as s
from functools import lru_cache
from math import comb
from itertools import product
q,n,l,I=s.symbols('q n l I')
# Base rank 3: total flags with prescribed ranks 1,2.
base={(1,):n,(2,):l,(1,2):I,():1}
@lru_cache(None)
def ga(a,b):
    if b==0 or b==a:return 1
    return s.expand(ga(a-1,b-1)+q**b*ga(a-1,b))
# flags of lifted subspaces over a two-dimensional kernel; j counts dimension in the kernel.
@lru_cache(None)
def alpha(S):
    rk=(*S,5);a=0
    for ds in product(range(3),repeat=len(S)):
        ds=(*ds,2); bs=tuple(r-d for r,d in zip(rk,ds))
        if min(bs)<0 or any(i>j for i,j in zip(bs,bs[1:])) or any(i>j for i,j in zip(ds,ds[1:])):continue
        ranks=tuple(sorted(set(bs)-{0,3}));weight=base[ranks]
        for j in range(len(ds)-1):
            weight*=ga(ds[j+1],ds[j])*q**(bs[j]*(ds[j+1]-ds[j]))
        a+=weight
    return s.expand(a)
def beta(S):
    return sum((-1)**(len(S)-mask.bit_count())*alpha(tuple(v for j,v in enumerate(S) if mask>>j&1)) for mask in range(1<<len(S)))
fs=set(range(1,5))
b=[s.factor(beta(tuple(sorted(fs-set(T))))) for T in ((),(1,),(2,),(3,),(1,3))]
for T,z in zip(((),(1,),(2,),(3,),(1,3)),b):print(T,z)
print('write in base gamma-type statistics: m=I-l-n+1, u=l-1, v=n-1')
m,u,v=s.symbols('m u v')
for z in b: print(s.collect(s.expand(z.subs({I:m+l+n-1}).subs({l:u+1,n:v+1})),[m,u,v]))
```
