```python
from math import comb,log
from functools import lru_cache
import random,numpy as np
from sympy import Poly,Symbol
@lru_cache(None)
def Q(n,k,q):
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(p,f,d,z,aug):
    b=B(d-(not aug));z*=(-1)**(d-1)
    for i,c in enumerate(f):
        for j,w in enumerate(b):p[i+j]+=z*c*w
@lru_cache(None)
def F(n,k,q):
    p=[0]*((n+k)//2+1)
    for i in range(n+1):
        for j in range(k+1):
            if (i,j)!=(n,k):add(p,F(i,j,q),n+k-i-j,Q(n,i,q)*comb(k,j),True)
    return tuple(p) if n+k else (1,)

# Adjoin m labeled generic points on one rational t-flat of PG(n-1,q),
# over a transcendental extension. Flats not spanning the t-flat consist
# of a rational space X and k independent extra points (coloops).
def get(n,t,q,m,r):
    @lru_cache(None)
    def sub(v,r,aug):
        p=[0]*((r-(not aug))//2+1)
        for s in range(t):
            for u in range(min(v-t,r-1-s)+1):
                N=Q(t,s,q)*Q(v-t,u,q)*q**((t-s)*u)
                for k in range(min(m,t-s-1,r-1-s-u)+1):
                    add(p,F(s+u,k,q),r-s-u-k,N*comb(m,k),aug)
        for u in range(min(v-t,r-1-t)+1):
            add(p,sub(t+u,t+u,True),r-t-u,Q(v-t,u,q),aug)
        return tuple(p)
    return sub(n,r,False)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots(np.exp([log(c)+i*s-log(g[0]) for i,c in enumerate(g)][::-1]))
    a=max(abs(z.imag/z));return -float(a) if a>1.e-6 else float(min(np.diff(np.sort(np.log(abs(z))))))
random.seed(177);best={}
for _ in range(6000):
    n=random.randrange(5,18);r=random.randint(5,n);t=random.randint(2,n)
    q=random.choice([2,5,11,101,1009,65537]);a=random.randint(0,n+3)
    m=max(1,q**a*random.choice([1,3,7])//random.choice([1,5,11]))
    g=get(n,t,q,m,r);s=gap(g)
    if r not in best or s<best[r][0]:best[r]=(s,n,t,q,m)
    if s<0:
        f=Poly.from_list(g[::-1],Symbol('t'))
        if sum(k for _,k in f.intervals())<f.degree():
            print("FOUND",r,n,t,q,m,g);raise SystemExit
print(best)
```

