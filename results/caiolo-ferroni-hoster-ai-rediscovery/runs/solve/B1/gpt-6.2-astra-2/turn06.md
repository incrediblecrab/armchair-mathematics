```python
from functools import cache
from math import comb
import numpy as np
@cache
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@cache
def mu(n,r,q):
    if r==0:return 1
    return q**comb(r,2)*gb(n-1,r-1,q)
@cache
def H(n,r,q,delta):
    if r<=1:return (int(not delta),)
    h=[mu(n-int(delta),r-int(delta),q)]*r
    for j in range(1,r-1):
        a=(gb(n-1,j-1,q) if delta else gb(n,j,q))*mu(n-j,r-j,q)
        lower=H(j,j,q,delta and j>=2)
        for i,v in enumerate(lower):
            for k in range(1,r-j):h[i+k]+=a*v
    return tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def bad(h):
    g=gamma(h);n=len(g)-1
    if n<2:return False
    if min(g)<=0:return min(g)<0
    s=(g[0]/g[-1])**(1/n)
    return max(abs(z.imag) for z in np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1]))>1e-6
for n in range(5,26):
    for r in range(5,n+1):
        for q in (2,3,7,17,101):
            maxD=(q-1)**(n-1)
            for D in (maxD,maxD//2, maxD//q, 2*maxD//3):
                h=[a-D*b for a,b in zip(H(n,r,q,False),H(n,r,q,True))]
                if bad(h):print('HIT',n,r,q,D,h);raise SystemExit
    print(n,flush=True)
```
