```python
from math import comb
from functools import lru_cache as cache
import numpy as np
from itertools import product
from pathlib import Path
src = '''
from math import comb
from functools import lru_cache
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def gg(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def addprod(a,b,c,m):
    for i,bi in enumerate(b):
        for j,cj in enumerate(c):
            a[i+j]+=bi*cj*m
@lru_cache(None)
def ff(i,j,q,p):
    d=i+j
    if not d: return (1,)
    f=[0]*(d//2+1)
    for u in range(i+1):
        for v in range(j+1):
            k=d-u-v
            if k: addprod(f,ff(u,v,q,p),gg(k),(-1)**(k+1)*ga(i,u,q)*ga(j,v,p))
    return tuple(f)
def hh(r,i,j,q,p):
    h=[0]*((r-1)//2+1)
    for u in range(min(i,r-1)+1):
        for v in range(min(j,r-1-u)+1):
            k=r-u-v
            addprod(h,ff(u,v,q,p),gg(k-1),(-1)**(k+1)*ga(i,u,q)*ga(j,v,p))
    return h
def roots(h):
    if len(h)<=1: return []
    # geometric coefficient scaling
    import math
    ls=(math.log(h[0])-math.log(h[-1]))/(len(h)-1)
    co=[math.exp(math.log(x)-math.log(h[0])+i*ls) for i,x in enumerate(h)]
    return np.roots(co[::-1])
'''
exec(src)
import marshal
with open('cfh_helpers.bin','wb') as f: marshal.dump(compile(src,'cfh','exec'),f)
print(hh(5,5,0,1,1),hh(5,5,0,2,1))
def test():
    worst=(1,None); n=0
    for r in [5,6,7,8,9,10,12,15]:
        for q,p in [(2,1),(3,1),(11,1),(101,1),(2,2),(11,2),(11,11),(101,11),(101,101)]:
            for i in [2,r//2,r-2,r-1,r,r+2]:
                for j in ([2,r//2,r,r+1,2*r,10*r, r*q, q**2,q**3] if p==1 else [2,r//2,r,r+1,2*r]):
                    if i+j<r: continue
                    h=hh(r,i,j,q,p)
                    a=roots(h); n+=1
                    if any(abs(x.imag)>1e-6 for x in a):
                        return ('candidate',r,i,j,q,p,h)
                    a=sorted(-x.real for x in a)
                    w=min((b-a)/b for a,b in zip(a,a[1:]))
                    if w<worst[0]: worst=(w,(r,i,j,q,p))
    return n,worst
print(test())
```
