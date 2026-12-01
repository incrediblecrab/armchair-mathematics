```python
from math import comb, prod
from fractions import Fraction as Q
import sympy as sp
from functools import lru_cache
x=sp.symbols('x')

def pm_gamma(s):
    # Perfect matroid design: s[i] = size of every rank i flat.
    r=len(s)-1
    @lru_cache(None)
    def sub(i,j):
        return Q(prod(s[j]-s[h] for h in range(i)),prod(s[i]-s[h] for h in range(i)))
    @lru_cache(None)
    def flag(S):
        return prod(sub(i,j) for i,j in zip(S,S[1:]+(r,)))
    def beta(S):
        from itertools import combinations
        return sum((-1)**(len(S)-k)*sum(flag(T) for T in combinations(S,k)) for k in range(len(S)+1))
    g=[0]*((r-1)//2+1)
    for m in range(1<<max(0,r-2)):
        if m&(m<<1): continue
        S=tuple(i for i in range(1,r) if not m>>(i-1)&1)
        g[m.bit_count()]+=beta(S)
    return g

for kind in ['bool','PG','AG']:
    for r in [5,7,9]:
        s=list(range(r+1)) if kind=='bool' else [0]+[(2**i-1 if kind=='PG' else 2**(i-1)) for i in range(1,r+1)]
        g=pm_gamma(s)
        print(kind,r,g if r==5 else [float(v/g[0]) for v in g])
```

