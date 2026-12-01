```python
from math import comb
from functools import lru_cache
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
# PG(a-1,q) with freely placed additional points, then optionally truncated.
def gam(r,cap,q,n):
    @lru_cache(None)
    def aug(i,j):
        d=i+j
        if d==0:return [1]
        f=[0]*(d+2)
        for a in range(i+1):
            for b in range(j+1):
                g=d-a-b
                if not g:continue
                w=ga(i,a,q)*comb(j,b)*(-1)**(g+1)
                for k,v in enumerate(aug(a,b)):f[k]+=w*v;f[k+g+1]-=w*v
        s=0
        for k in range(d+1):s+=f[k];f[k]=s
        return f[:-1]
    # H*_{0,top} = sum_{j<top} (-1)^(gap+1) F*_{0,j}(1+...+x^(gap-1)).
    h=[0]*(cap+1)
    for i in range(min(r,cap-1)+1):
        for j in range(min(n,cap-i-1)+1):
            g=cap-i-j;w=ga(r,i,q)*comb(n,j)*(-1)**(g+1)
            for k,v in enumerate(aug(i,j)):h[k]+=w*v;h[k+g]-=w*v
    s=0
    for k in range(cap):s+=h[k];h[k]=s
    h.pop();assert h==h[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(h[k])
        for a in range(cap-2*k):h[k+a]-=g[-1]*comb(cap-1-2*k,a)
    aug.cache_clear()
    return g
q=65536
for r in [5,7,9]:
    print('rank',r)
    for n in [0,1,2,3,4,10,100,256,65536]:
        g=gam(r,r,q,n)
        print(n,[round(c/g[0],8) for c in g[1:]],np.roots([c/g[0] for c in reversed(g)]))
```
