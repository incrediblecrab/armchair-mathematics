```python
from math import comb,log
from functools import cache
from itertools import product,combinations_with_replacement
from collections import Counter
import numpy as np,time
from sympy import Poly, symbols,oo
x=symbols('x')
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def gp(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def calc(r,row):
    c=[0]*(r//2+1)
    for s,f,v in row:
        d=r-s;v*=(-1)**(d+1)
        for i,b in enumerate(f):
            for j,a in enumerate(gp(d)):c[i+j]+=a*b*v
    return tuple(c)
def go(q):
    @cache
    def armcounts(arms):
        if not arms:return {():1}
        ret=Counter()
        for i in range(arms[-1]+1):
            b=G(arms[-1],i,q)
            for k,v in armcounts(arms[:-1]).items():
                ret[tuple(sorted((*k,i) if i else k))]+=v*b
        return ret
    @cache
    def row(t,arms):
        r=t+sum(arms);out=[]
        for a,v in armcounts(arms).items():
            s=sum(a)
            for j in range(t+1):
                if j+s==r:continue
                out.append((j+s,f(j,a),v*G(t,j,q)*q**((t-j)*s)))
        return out
    @cache
    def f(t,a):return calc(t+sum(a),row(t,a)) if t or a else (1,)
    def h(t,a,R):
        r=t+sum(a); rr=[l for l in row(t,a) if l[0]<R]
        return calc(R+1,rr+[(R,calc(R,rr),1)])[1:]
    return h
def score(g):
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    z=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(z.imag)>1.e-6*np.maximum(1e-250,abs(z))):
        p=Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-oo,0)<p.degree():return 2
        return 0
    z=sorted(abs(z))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(z,z[1:]) if v)
def parts(n,m=1):
    if n==0:yield ()
    for i in range(m,n+1):
        for a in parts(n-i,i):yield (i,*a)
best={};t0=time.time();ct=0
for q in [2,17,1009,65537]:
    h=go(q)
    for r in range(5,16):
        for t in range(1,r-1):
            for a in parts(r-t):
                if len(a)<2:continue
                for R in range(max(5,r-3),r+1):
                    g=h(t,a,R);v=score(g);ct+=1
                    if v>1:print('FOUND',q,t,a,R,g);raise SystemExit
                    if R not in best or v>best[R][0]:best[R]=(v,q,t,a)
        if time.time()-t0>235:break
    if time.time()-t0>235:break
print(ct,best)
```
