```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np
@lru_cache(None)
def down(a):
    if len(a)<=1:return Q(1)
    return down(a[:-1])*Q(a[-1],sum(a))
@lru_cache(None)
def comps(n,r):
    if r==1:return [(n,)] if n>=1 else []
    return [(v,)+a for v in range(1,n-r+2) for a in comps(n-v,r-1)]
def flaggamma(a):
    r=len(a);g=[Q(0)]*((r+1)//2)
    for k in range(len(g)):
        for S in combinations(range(1,r-1),k):
            if any(j==i+1 for i,j in zip(S,S[1:])):continue
            for z in range(1<<k):
                p=Q((-1)**(k-z.bit_count()));i=0
                for j,s in enumerate(S):
                    if z>>j&1:p*=down(a[i:s]);i=s
                g[k]+=p*down(a[i:])
    return g
def search(n,r):
    mx=None;mn=None
    for a in comps(n,r):
        g=flaggamma(a)
        w=np.roots([float(v/g[0]) for v in g[::-1]])
        if np.max(np.abs(w.imag))>1e-8:return 'nonreal term',a
        w=sorted(w.real)
        if mx is None:mx=[(-1e100,None)]*len(w);mn=[(1e100,None)]*len(w)
        for k,v in enumerate(w):
            mx[k]=max(mx[k],(v,a));mn[k]=min(mn[k],(v,a))
    gaps=[(mx[k],mn[k+1]) for k in range(len(w)-1)]
    for aa,bb in gaps:
        if aa[0]>=bb[0]:return 'no common interlacer',aa,bb
    return 'common',[(round(a[0],6),round(b[0],6)) for a,b in gaps]
for n in range(5,14):
    print(n,[(r,search(n,r)) for r in range(5,n+1)],flush=True)
```

