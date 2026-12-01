```python
from math import comb,log
from functools import cache
import numpy as np, sympy as sp, random, time
z=sp.Symbol("z");rng=random.Random(4377)
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def K(d):return tuple((-1)**(d+1+i)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            for k,v in enumerate(K(R-i)):f[j+k]+=c*b*v
    return tuple(f)
def build(q,s):
    @cache
    def ns(D,B,u):
        h=[0]*(min(B,u)+1)
        for e in range(len(h)-1,-1,-1):
            h[e]=G(B,e,s)*G(D-e,u-e,q)-sum(G(b,e,s)*h[b] for b in range(e+1,len(h)))
            assert h[e]>=0
        return tuple(h)
    @cache
    def row(D,B,J):
        return [(u+j,f(u,b,j),v*G(J,j,s)*s**(j*(B-b)))
                for u in range(D+1) for b,v in enumerate(ns(D,B,u)) if v
                for j in range(J+1) if u+j<D+J]
    @cache
    def f(D,B,J):
        return calc(D+J,row(D,B,J)) if D+J else (1,)
    def h(D,B,J,R):
        rr=[v for v in row(D,B,J) if v[0]<R]
        return calc(R+1,rr+[(R,calc(R,rr),1)])[1:]
    return h
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    if max(h)>650:return 0
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-6*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
best={};t0=time.time();ct=0
for s,k in [(2,2),(2,8),(2,32),(2,128),(13,3),(13,11),(257,2),(257,5),(1009,16)]:
    h=build(s**k,s)
    for i in range(2500):
        R=rng.randrange(5,15);D=rng.randrange(2,R+2);B=rng.randrange(D+1);J=rng.randrange(max(1,R-D),R+1)
        g=h(D,B,J,R);v=score(g);ct+=1
        if v>1:print('FOUND',s,k,D,B,J,R,g);raise SystemExit
        if R not in best or v>best[R][0]:best[R]=(v,s,k,D,B,J)
        if time.time()-t0>235:break
    if time.time()-t0>235:break
print(ct,best)
```
