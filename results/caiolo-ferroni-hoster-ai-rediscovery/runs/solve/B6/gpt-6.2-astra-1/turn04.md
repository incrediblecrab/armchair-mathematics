```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
@lru_cache(None)
def binq(n,k,q):
    if k==0 or k==n:return 1
    if k>n or k<0:return 0
    return binq(n-1,k-1,q)+q**k*binq(n-1,k,q)

def count(n,k,q):
    # q<0: affine geometry of rank n over field of order -q
    if q<0:return 1 if k==0 else (-q)**(n-k)*binq(n-1,k-1,-q)
    return binq(n,k,q)

def calc(rmax,q,p):
    def compute(r,terms):
        f=[0]*(r+1);h=[0]*(r+1)
        for k,m,ft in terms:
            s=r-k
            m*= -1 if s%2==0 else 1
            for i,a in enumerate(ft):
                v=m*a
                h[i+s]-=v
                for j in range(i,i+s+1):f[j]+=v
        return tuple(f),tuple((a+b) for a,b in zip(f,h))[:-1]
    @lru_cache(None)
    def grid(a,b):
        if a+b==0:return (1,)
        return compute(a+b,((i+j,count(a,i,q)*count(b,j,p),grid(i,j)) for i in range(a+1) for j in range(b+1) if i+j<a+b))[0]
    def trunc(r,a,b):
        return compute(r,((i+j,count(a,i,q)*count(b,j,p),grid(i,j)) for i in range(min(r-1,a)+1) for j in range(min(b,r-1-i)+1)))[1]
    return trunc
def margin(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    if len(g)==3:
        a,b,c=g
        return (b*b-4*a*c)/(b*b)
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return -sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep
best={}
for q,p in [(q,p) for q in [2,17,101,-2,-17,-101] for p in [1,2,17,101,-17]]:
    fn=calc(12,q,p)
    for r in range(5,13):
        for a in range(2,r+2):
            for b in sorted(set([max(1,r-a),max(1,r-a+1),r//2,r,r+1]+([2*r,5*r,50,1000,1000000] if p==1 else []))):
                if a+b<r:continue
                h=fn(r,a,b);m=margin(h)
                if r not in best or m<best[r][0]:best[r]=(float(m),(q,p,a,b))
                if m<0: print('candidate',r,q,p,a,b,h);raise SystemExit
print(best)
```
