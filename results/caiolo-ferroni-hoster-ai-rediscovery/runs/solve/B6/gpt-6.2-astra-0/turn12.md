```python
from math import comb, log, exp
from functools import cache
from itertools import accumulate
import numpy as np

@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def calc(A,r,u):
    ds=[0]*(r+u+1)
    for k,row in enumerate(A[:r]):
        for i,v in enumerate(row):
            v*=(-1)**(r-k+1)
            ds[i]+=v
            ds[i+r-k+u]-=v
    return tuple(accumulate(ds[:-1]))

@cache
def Fpg(r,q):
    if r==0:return (1,)
    return calc([[G(r,k,q)*v for v in Fpg(k,q)] for k in range(r)],r,1)

@cache
def rows(s,b,d,q):
    # Project PG(s+b-1,q) from a generic d-dimensional vector subspace of a fixed s-space.
    r=s+b-d
    a=[[0]*(k+1) for k in range(r)]
    for j in range(b+1):
        for h in range(s-d):
            k=j+h
            cnt=G(s,h,q)*G(b,j,q)*q**((s-h)*j)
            for i,v in enumerate(Fpg(k,q)):a[k][i]+=cnt*v
        if j<b:
            cnt=G(b,j,q)
            for i,v in enumerate(F(s,j,d,q)):a[s-d+j][i]+=cnt*v
    return a
@cache
def F(s,b,d,q):
    return calc(rows(s,b,d,q),s+b-d,1)

def gamma(h):
    a=list(h); d=len(h)-1; out=[]
    for i in range(d//2+1):
        v=a[i];out.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return out

def margin(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    m=len(g)-1;scale=(log(g[0])-log(g[-1]))/m
    z=np.roots([exp(log(v)+i*scale-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if any(z.imag):return -max(abs(z.imag)/abs(z.real))
    z=np.sort(z.real);return min(np.diff(z)/abs(z[:-1]))

best={}
for q in (2,5,101,2**24):
    for s in range(2,15):
        for d in range(1,s):
            for b in range(1,13):
                a=rows(s,b,d,q)
                for r in range(max(5,len(a)-4),min(17,len(a))+1):
                    h=calc(a,r,0);g=gamma(h);z=margin(g)
                    if z<0:print("candidate",s,b,d,q,r,g);quit()
                    if z<best.get(r,(2,))[0]:best[r]=(z,(s,b,d,q))
print(sorted(best.items()))
```
