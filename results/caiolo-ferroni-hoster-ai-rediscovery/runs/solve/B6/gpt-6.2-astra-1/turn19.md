```python
from math import comb, log, exp
from functools import cache
import numpy as np

@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def build(q,Q):
    @cache
    def avoid(b,k,j):
        return sum((-1)**d*q**comb(d,2)*G(k,d,q)*G(b-d,j-d,Q) for d in range(min(k,j)+1))
    @cache
    def fh(a,b,k,R):
        if not R:return (1,), (1,)
        f=[0]*(R+1);h=f.copy()
        for u in range(k+1):
            for i in range(u,min(a-k+u,R-1)+1):
                N=G(k,u,q)*G(a-k,i-u,q)*q**((k-u)*(i-u))
                for j in range(u,min(b,R-1+u-i)+1):
                    s=R-i-j+u
                    m=avoid(b-u,k-u,j-u)*N*(-1)**(s+1)
                    if not m:continue
                    for t,z in enumerate(fh(i,j,u,R-s)[0]):
                        v=z*m
                        for l in range(t,t+s):h[l]+=v
                        f[t+s]+=v
        return tuple(v+w for v,w in zip(f,h)),tuple(h[:-1])
    return fh

def margin(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep)

best={}
for q,e in [(2,2),(2,8),(2,32),(7,2),(7,5),(101,2),(101,4),(257,8)]:
    f=build(q,q**e)
    for n in range(5,18):
        for k in range(1,n):
            for a in range(k,n+1):
                b=n+k-a
                for r in {n,max(5,n-2)}:
                    h=f(a,b,k,r)[1]
                    m=margin(h)
                    if r not in best or m<best[r][0]:best[r]=(m,(q,e,a,b,k,r))
                    if m<0:print("candidate",q,e,a,b,k,r,h);raise SystemExit
print(best)
```
