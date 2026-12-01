```python
from math import comb, log, exp
from functools import cache
import numpy as np

@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def calc(r,terms):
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
def col(n,b,q):
    return calc(n+b,((i+j,G(n,i,q)*comb(b,j),col(i,j,q)[0])
                     for i in range(n+1) for j in range(b+1) if i+j<n+b))

@cache
def principal(n,s,q,m,R):
    def terms():
        for i in range(R):
            if i>=s:yield i,G(n-s,i-s,q),principal(i,s,q,m,i)[0]
            for j in range(max(0,i+s-n),min(i,s-1)+1):
                N=G(s,j,q)*G(n-s,i-j,q)*q**((s-j)*(i-j))
                for k in range(min(m,R-i-1,s-j-1)+1):
                    yield i+k,N*comb(m,k),col(i,k,q)[0]
    return calc(R,terms())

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
for r in range(5,15):
    for n in [r,r+1]:
        for q in [2,17,257,2**20]:
            for s in range(2,n+1):
                for m in {1,2,q,q**(s//2),q**(s-1),q**s}:
                    h=principal(n,s,q,m,r)[1]
                    v=margin(h)
                    if r not in best or v<best[r][0]:best[r]=(float(v),(n,s,q,m))
                    if v<0:print("candidate",r,n,s,q,m,h);raise SystemExit
print(best)
```
