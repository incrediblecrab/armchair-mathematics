```python
from math import comb, log, exp,prod
from functools import cache
from itertools import product
from collections import Counter
import numpy as np
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def build(q):
    @cache
    def trip(n,x,y,z):
        if x+y>n:return 0
        return G(n,x,q)*G(n-x,y,q)*q**(x*y)*sum(
            G(x,w,q)*G(y,w,q)*prod(q**w-q**i for i in range(w))*G(n-x-y,z-w,q)*q**((x+y-w)*(z-w)) 
            for w in range(min(x,y,z)+1))
    @cache
    def lower(k,ds):
        res=Counter()
        for t in range(k+1):
            n=k-t
            for xyz in product(range(n+1),repeat=3):
                m=G(k,t,q)*trip(n,*xyz)
                if not m:continue
                for abc in product(*(range(d-k+1) for d in ds)):
                    vs=tuple(sorted(t+x+a for x,a in zip(xyz,abc)))
                    res[t,vs]+=m*prod(G(d-k,a,q)*q**((n-x)*a) for d,a,x in zip(ds,abc,xyz))
        return res
    @cache
    def fh(k,ds,R):
        if not R:return (1,), (1,)
        p=[0]*(R+1);h=p.copy()
        for (t,vs),m in lower(k,ds).items():
            j=sum(vs)-t;s=R-j
            if s<=0:continue
            m*=1 if s%2 else -1
            for i,a in enumerate(fh(t,vs,j)[0]):
                v=m*a
                for z in range(i,i+s):h[z]+=v
                p[i+s]+=v
        return tuple(a+b for a,b in zip(p,h)),tuple(h[:-1])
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
for q in [2,17,257,2**20]:
    f=build(q)
    for k in range(1,9):
        for a,b,c in [(0,0,0),(0,0,1),(0,1,1),(1,1,1),(0,0,4),(0,2,4),(1,3,4)]:
            ds=(k+a,k+b,k+c);n=sum(ds)-k
            for r in range(max(5,n-3),n+1):
                h=f(k,ds,r)[1];m=margin(h)
                if r not in best or m<best[r][0]:best[r]=(m,(q,k,ds))
                if m<0:print("candidate",r,q,k,ds,h);raise SystemExit
print(best)
```
