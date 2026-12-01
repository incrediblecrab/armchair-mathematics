```python
from math import comb
from itertools import combinations
from functools import cache
import numpy as np
@cache
def Z(k):
    return tuple((-1)**i*comb(k-i,i) for i in range(1+k//2))
def flag(s):
    # Prefix i: clear probabilities by multiplying by the number of shuffles.
    r=len(s)-1; g=[None]*(r+1); D=[1]*(r+1)
    for j in range(1,r+1):
        for i in range(j):
            D[i]*=comb(s[j]-s[i]-1,s[j]-s[j-1]-1)
        p=[D[0]*z for z in Z(j-1)]
        for i in range(1,j-1):
            m=comb(s[j],s[i])*D[i]
            for k,v in enumerate(Z(j-i-2)):
                for l,f in enumerate(g[i]):
                    p[k+l+1]+=m*v*f
        g[j]=p
    return g[r]
print("rank 5 Boolean flag gamma", flag((0,1,2,3,4,5)))
for n in (10,12,14,16):
    for r in range(5,n+1):
        lo=hi=None
        for seq in combinations(range(2,n),r-2):
            s=(0,1,*seq,n);p=flag(s)
            z=sorted([-x.real for x in np.roots(p[::-1])])
            if lo is None:lo=z[:];hi=z[:]
            else:lo=list(map(min,lo,z));hi=list(map(max,hi,z))
        gap=min((lo[i+1]/hi[i] for i in range(len(hi)-1)),default=1e9)
        print(n,r,round(gap,3),end="; ")
    print(flush=True)
```
