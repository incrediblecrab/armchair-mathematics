```python
from math import comb
from functools import cache
from itertools import accumulate
import numpy as np

@cache
def G(n,k,q):
    if k==0 or k==n: return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

@cache
def rows(a,b,c,q):
    # All projective points in V1 union V2, with common rank c
    # and respective ranks a,b modulo their intersection.
    r=a+b+c
    rows=[[0]*(k+1) for k in range(r)]
    for h in range(c+1):
        for i in range(a+1):
            for j in range(b+1):
                k=h+i+j
                if k==r: continue
                n=G(c,h,q)*G(a,i,q)*G(b,j,q)*q**((i+j)*(c-h))
                for u,v in enumerate(F(i,j,h,q)): rows[k][u]+=n*v
    return rows

def calc(rows,r,u):
    ds=[0]*(r+u+1)
    for k,row in enumerate(rows[:r]):
        for i,v in enumerate(row):
            v*=(-1)**(r-k+1)
            ds[i]+=v
            ds[i+r-k+u]-=v
    return list(accumulate(ds[:-1]))

@cache
def F(i,j,h,q):
    return calc(rows(i,j,h,q),i+j+h,1) if i+j+h else [1]

def gamma(h):
    a=h.copy()
    d=len(a)-1
    g=[]
    for i in range(d//2+1):
        v=a[i]
        g.append(v)
        for j in range(d-2*i+1): a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return g

def margin(g):
    if len(g)==3: return (g[1]**2-4*g[0]*g[2])/g[1]**2
    z=np.roots([v/max(g) for v in reversed(g)])
    if any(z.imag): return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real)
    return min(np.diff(z)/abs(z[:-1]))

best={}
for q in (2,7,101,1009):
    for a in range(1,8):
        for b in range(1,a+1):
            for c in range(1,8):
                for r in range(5,min(16,a+b+c)+1):
                    h=calc(rows(a,b,c,q),r,0)
                    g=gamma(h)
                    s=margin(g)
                    if s<0:
                        print("candidate",q,a,b,c,r,h,g)
                        quit()
                    if s<best.get(r,(2,))[0]: best[r]=(s,(a,b,c,q))
for k,v in sorted(best.items()): print(k,v)
```
