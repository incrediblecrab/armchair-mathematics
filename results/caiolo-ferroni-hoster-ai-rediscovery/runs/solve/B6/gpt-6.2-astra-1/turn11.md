```python
from math import comb,log,exp
from functools import cache
import numpy as np
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def cm(r,terms):
    if not r:return (1,), (1,)
    p=[0]*(r+1);h=p.copy()
    for k,m,ft in terms:
        s=r-k
        m*=1 if s%2 else -1
        for i,a in enumerate(ft):
            v=m*a
            for j in range(i,i+s):h[j]+=v
            p[i+s]+=v
    return tuple(a+b for a,b in zip(p,h)),tuple(h[:-1])
@cache
def pg(i,q):
    return cm(i,((k,G(i,k,q),pg(k,q)[0]) for k in range(i)))
@cache
def proj(s,b,c,q,r):
    def terms():
        for i in range(min(c,r)):
            for j in range(min(b,r-1-i)+1):
                yield i+j,G(s,i,q)*G(b,j,q)*q**((s-i)*j),pg(i+j,q)[0]
        for j in range(min(b,r-c-1)+1):
            yield c+j,G(b,j,q),proj(s,j,c,q,c+j)[0]
    return cm(r,terms())
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
def margin(g):
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return -sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep
best={}
for r in range(5,20):
 for b in range(1,r):
  for tr in [0,1,3]:
   c=r+tr-b
   for e in [1,2,5]:
    for q in [2,3,11,101,2**20]:
     h=proj(c+e,b,c,q,r)[1]
     g=gamma(h);m=margin(g)
     if r not in best or m<best[r][0]:best[r]=(float(m),(b,c,e,q))
     if m<0:print("candidate",r,b,c,e,q,h);raise SystemExit
print(best)
```

