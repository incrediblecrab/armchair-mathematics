```python
from math import comb, log
from functools import lru_cache
import numpy as np
from sympy import Poly, Symbol
from random import Random

# Represented over GF(q^e): all rational points of PG(n-1,q),
# together with all GF(q^e)-points on one rational t-dimensional
# vector subspace. By symmetry a flat has type (y,w,k): rich-space
# dimension y, rational intersection dimension w, extra rational rank k.
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def yc(y,w,a,b,q,p):
    return Q(w,b,q)*sum((-1)**h*q**comb(h,2)*Q(w-b,h,q)*Q(y-b-h,a-b-h,p)
                         for h in range(min(w-b,a-b)+1))
@lru_cache(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def get(n,t,q,e,r):
    p=q**e
    @lru_cache(None)
    def sub(y,w,k,r,aug):
        if not r:return (1,)
        g=[0]*((r-(not aug))//2+1)
        for a in range(min(y,r-1)+1):
            for b in range(min(w,a)+1):
                c=yc(y,w,a,b,q,p)
                if not c:continue
                for l in range(min(k,r-1-a)+1):
                    d=r-a-l;z=(-1)**(d-1)*c*Q(k,l,q)*q**((w-b)*l)
                    for i,u in enumerate(sub(a,b,l,a+l,True)):
                        for j,v in enumerate(B(d-(not aug))):g[i+j]+=z*u*v
        return tuple(g)
    return sub(t,t,n-t,r,False)

def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots(np.exp([log(c)+i*s-log(g[0]) for i,c in enumerate(g)][::-1]))
    a=max(abs(z.imag/z));return -float(a) if a>1.e-6 else float(min(np.diff(np.sort(np.log(abs(z))))))
rng=Random(113);best={}
for _ in range(1200):
    n=rng.randrange(5,16);r=rng.randint(5,n);t=rng.randint(2,n-1)
    q=rng.choice([2,3,7,31,101]);e=rng.choice([2,3,4,6,9,20])
    g=get(n,t,q,e,r);s=gap(g)
    if r not in best or s<best[r][0]:best[r]=(s,n,t,q,e)
    if s<0:
        f=Poly.from_list(g[::-1],Symbol('t'))
        if sum(k for _,k in f.intervals())<f.degree():
            print("FOUND",r,n,t,q,e,g);break
else:print(best)
```
