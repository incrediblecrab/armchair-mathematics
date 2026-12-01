```python
from math import comb, gcd
from functools import lru_cache
import sympy as sp
x=sp.symbols('x')
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def G(n,r,q):
    if not r:return (1,)
    h=[0]*(r+2)
    for k in range(r):
        gap=r-k;w=ga(n,k,q)*(-1)**(gap+1)
        for j,c in enumerate(G(k,k,q)):h[j]+=w*c;h[j+gap+1]-=w*c
    a=0
    for j in range(r+1):a+=h[j];h[j]=a
    return tuple(h[:-1])
def pgam(n,s,q):
    h=list(G(n,s,q));g=[]
    for k in range(s//2+1):
        g.append(h[k])
        for j in range(s-2*k+1):h[k+j]-=g[-1]*comb(s-2*k,j)
    return g
def interval_pencil(n,s,q):
    A=ga(n,s,q);a=pgam(n,s,q);R=[]
    for h in range(s,n):
        B=ga(h,s,q);b=pgam(h,s,q)
        c=[A*v-B*w for v,w in zip(b,a)]
        p=sp.Poly.from_list([v//gcd(*c) for v in c[::-1]],x,domain=sp.ZZ)
        v=p.intervals(eps=sp.Rational(1,10**18))
        if len(v)!=len(c)-1:return 'nonreal or multiple',h
        R.append([t[0] for t in v])
    K=len(R[0])
    for j in range(K-1):
        if max(z[j][0] for z in R)>min(z[j+1][1] for z in R):return 'no common interlacer',j
        if max(z[j][1] for z in R)>=min(z[j+1][0] for z in R):return 'precision tie',j
    return 'common interlacer'
for t in [(10,4,2),(14,6,2),(18,8,7),(22,10,16),(24,10,256),(30,12,65536),(34,16,65536)]:
    print(t,interval_pencil(*t),flush=True)
```
