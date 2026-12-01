```python
from functools import lru_cache
from math import comb
import random, time
import numpy as np
import sympy as sp

@lru_cache(None)
def Q(n,k,q):
    if q==1: return comb(n,k)
    a=b=1
    for j in range(min(k,n-k)):
        a*=q**(n-j)-1
        b*=q**(j+1)-1
    return a//b

@lru_cache(None)
def F(d,n,q):
    if not d: return (1,)
    out=[0]*(d//2+1)
    for k in range(d):
        h=d-k
        c=Q(n,k,q)*(-1)**(h-1)
        for i in range(h//2+1):
            b=c*(-1)**i*comb(h-i,i)
            for j,u in enumerate(F(k,k,q)): out[i+j]+=b*u
    return tuple(out)

def gamma(r,n,f,h,q):
    d=r-1
    m=Q(n,d,q)-h*Q(f,d,q)
    return tuple(m*u+h*v-w for u,v,w in zip(F(d,d,q),F(d,f,q),F(d,n,q)))

def exactneg(g):
    if len(g)==3:
        a,b,c=g
        return b*b-4*a*c<0
    if len(g)==4:
        d,c,b,a=g
        return 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d<0
    f=sp.Poly.from_list(list(reversed(g)),sp.Symbol('t'))
    return sum(k for _,k in f.intervals())<f.degree()

rng=random.Random(631)
num=low=0; start=time.monotonic()
while num<65000 and time.monotonic()-start<180:
    r=rng.randint(5,15)
    q=rng.choice([2,3,4,8,16,101,256])
    n=r+rng.randrange(1,25)
    f=rng.randint(r,n-1)
    # Graphs of maps forming a lifted maximum-rank-distance code:
    # f-subspaces in dimension n, with pairwise intersection <= r-2.
    e=max(f,n-f)*max(0,min(f,n-f)-(f-r+2)+1)
    H=q**e
    h=rng.choice([1,H,max(1,H//2),rng.randint(1,H)])
    g=gamma(r,n,f,h,q)
    if len(g)<=4:
        bad=exactneg(g)
        low+=1
    else:
        roots=np.roots([float(v/g[0]) for v in reversed(g)])
        bad=any(abs(z.imag)>1e-6*abs(z) for z in roots) and exactneg(g)
    if bad:
        print("candidate",r,n,f,h,q,"gamma",g)
        break
    num+=1
print("checked",num,"including",low,"by exact discriminant")
print("paving sanity check U(3,4)",gamma(3,4,3,0,1))
```
