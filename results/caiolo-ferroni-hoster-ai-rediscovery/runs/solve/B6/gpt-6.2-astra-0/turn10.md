```python
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
# Ascents recorded in a mask from the left. Append the new smallest
# for a dense cone in the leading term; allow every insertion for a coloop.
def insert(v,n,q):
    out=[0]*(1<<n)
    weights=[q**j if q is not None else int(j==n) for j in range(n+1)]
    for s,a in enumerate(v):
        if not a:continue
        out[s]+=a*weights[n]
        if weights[0]:out[(s<<1)+1]+=a
        for j in range(1,n):
            if weights[j]:
                t=(s & ((1<<(j-1))-1)) | (1<<j) | ((s>>j)<<(j+1))
                out[t]+=a*weights[j]
    return out
def gamma(v,n):
    g=[0]*((n-1)//2+1)
    for s in range(1<<(n-2)):
        if not s&(s>>1):g[s.bit_count()]+=v[s]
    return g
def margin(g):
    while len(g)>1 and not g[-1]:g.pop()
    if len(g)<3:return 2.
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    z=np.roots([a/max(g) for a in reversed(g)])
    if any(z.imag):return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real);return min(np.diff(z)/abs(z[:-1]))
best={}
def run(q,maxn):
    def go(v,n,p):
        if n>=5:
            g=gamma(v,n); s=margin(g.copy())
            if s<best.get(n,(2.,))[0]:best[n]=(s,p,g)
            if s<-.00001:print("CANDIDATE",p,g,s,flush=True);quit()
        if n==maxn:return
        for t in (1,q):go(insert(v,n,t),n+1,p+(t,))
    go([1],1,())
for q,maxn in [(None,12),(32,11),(2,10)]:
    run(q,maxn)
for n,row in best.items():print(n,row)
```
