```python
from math import comb, log
from functools import lru_cache
import numpy as np
from sympy import Poly, Symbol
from itertools import product

# Target density transitions rather than sampling field sizes independently:
# freely add m elements to PG(d-1,q), then truncate to rank r.
# The subflat types below the top are PG(j-1,q) direct sum Boolean(k).
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

@lru_cache(None)
def geom(d):
    # (1+x+...+x^d)/(1+x)^d in t=x/(1+x)^2.
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))

@lru_cache(None)
def term(j,k,q,d,aug):
    a=F(j,k,q); b=geom(d if aug else d-1)
    p=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for l,v in enumerate(b): p[i+l]+=(-1)**(d-1)*c*v
    return tuple(p)

@lru_cache(None)
def F(j,k,q):
    if not(j or k):return (1,)
    p=[0]*((j+k)//2+1)
    for a,b in product(range(j+1),range(k+1)):
        d=j+k-a-b
        if d:
            n=ga(j,a,q)*comb(k,b)
            for i,v in enumerate(term(a,b,q,d,True)):p[i]+=n*v
    return tuple(p)

def H(r,n,q,m):
    p=[0]*((r-1)//2+1)
    for j in range(min(n,r-1)+1):
        for k in range(min(m,r-1-j)+1):
            z=ga(n,j,q)*comb(m,k)
            for i,v in enumerate(term(j,k,q,r-j-k,False)):p[i]+=z*v
    return p

def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=np.exp([log(c)+i*s-log(g[0]) for i,c in enumerate(g)])
    z=np.roots(a[::-1]); u=max(abs((z.imag)/z))
    if u>1.e-6:return -float(u)
    return float(min(np.diff(np.sort(np.log(abs(z))))))

best={}
for q in (2,7,101,1009):
    for r in (5,6,7,8,9,10,12,15,18,21):
        for n in {r,max(r-2,2),max(2,r//2),r+3}:
            for a in range(min(n+2,10)):
                for num,den in ((1,4),(1,1),(3,1)):
                    m=max(r-n,(q**a*num)//den)
                    g=H(r,n,q,m);s=gap(g)
                    if r not in best or s<best[r][0]:best[r]=(s,n,q,m)
                    if s<0:
                        f=Poly.from_list(g[::-1],Symbol('t'))
                        if sum(k for _,k in f.intervals())<f.degree():
                            print("FOUND",r,n,q,m,g);raise SystemExit
print(best)
```
