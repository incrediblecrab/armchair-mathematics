```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np

def dual(top,lower,rank):
    @lru_cache(None)
    def rec(s):
        r=rank(s)
        if not r:return (1,), (1,)
        f=[0]*(r+1); h=f.copy()
        for t,m in lower(s):
            j=rank(t); m*=(-1)**(r-j)
            for i,a in enumerate(rec(t)[0]):
                v=m*a
                h[i+r-j]+=v
                for k in range(i,i+r-j+1):f[k]-=v
        h=[a+b for a,b in zip(h,f)]
        assert h[-1]==0 and h[:-1]==h[-2::-1]
        return tuple(f),tuple(h[:-1])
    return rec(top)[1]
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
def test(g):
    if len(g)==3:
        a,b,c=g
        return float((b*b-4*a*c)/(b*b))
    d=len(g)-1; l=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+l*i) for i,a in enumerate(g)]
    z=np.roots(co[::-1])
    v=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return -v if any(abs(a.imag)>abs(a)*1e-6 for a in z) else v
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
best={}
for r in range(5,16):
    for n in [r,r+1,r+3,r*2]:
        for q in [1,2,3,7,17,101]:
            for aff in ([False,True] if q>1 else [False]):
                def num(j,k):
                    if j==r:j=n
                    if aff:return 1 if k==0 else q**(j-k)*gauss(j-1,k-1,q)
                    return gauss(j,k,q)
                h=dual(r,lambda j:((k,num(j,k)) for k in range(j)),lambda j:j)
                g=gamma(h);t=test(g)
                if r not in best or t<best[r][0]:best[r]=t,(n,q,aff)
                if t<0: print("candidate",r,n,q,aff,g);raise SystemExit
print(best)
```
