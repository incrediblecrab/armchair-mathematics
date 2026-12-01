```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols, ZZ
x=symbols('x')
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def f(n,r,q):
    if not r:return (1,)
    h=[0]*(r+2)
    for k in range(r):
        gap=r-k;w=ga(n,k,q)*(-1)**(gap+1)
        for j,c in enumerate(f(k,k,q)):h[j]+=w*c;h[j+gap+1]-=w*c
    a=0
    for j in range(r+1):a+=h[j];h[j]=a
    return tuple(h[:-1])
@lru_cache(None)
def gam(n,r,q):
    h=list(f(n,r,q));g=[]
    for k in range(r//2+1):
        g.append(h[k])
        for j in range(r-2*k+1):h[k+j]-=g[-1]*comb(r-2*k,j)
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
from math import gcd,lcm
def roots(g):
    P=Poly.from_list([a//gcd(*g) for a in reversed(g)],x,domain=ZZ)
    # count distinct real roots exactly via isolating intervals with multiplicities
    return sum(k for _,k in P.intervals())
n,s,q=34,16,65536
hs=[21,32,26];weights=[100,100,1]
c=lcm(*(ga(h,s,q) for h in hs))
g=[-c*sum(weights)*a for a in gam(n,s,q)]
for h,w in zip(hs,weights):
    for j,a in enumerate(gam(h,s,q)):g[j]+=ga(n,s,q)*(c//ga(h,s,q))*w*a
print("previous formal suspect: degree",len(g)-1,"real roots",roots(g),flush=True)
rr=random.Random(44);best=1;checked=0;bad=0;ex=None
for it in range(12000):
    s=rr.randint(4,16);q=rr.choice([2,4,16,256,65536]);h=s+rr.randint(1,8);n=rr.randint(h+1,2*h+8)
    # In general, maximum lifted MRD size for distance h-s+1
    m=n-h;maxN=q**(max(m,h)*max(0,min(m,h)-h+s))
    c=rr.choice([1,maxN,maxN//2,maxN//q,maxN-1]);v=ga(n,s,q)-c*ga(h,s,q)
    g=[v*a+c*b-d for a,b,d in zip(gam(s,s,q),gam(h,s,q),gam(n,s,q))]
    sc=score(g)
    if sc<best:best=sc;ex=n,s,q,h,c
    if sc<0:
        checked+=1
        if roots(g)<len(g)-1:
            print("actual suspect",ex,(n,s,q,h,c),g,flush=True);bad+=1;break
print("screened",it+1,"closest",best,"exactly checked",checked,"failures",bad,"parameters",ex)
```
