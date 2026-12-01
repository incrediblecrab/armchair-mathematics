```python
from math import comb,log
from functools import cache
import numpy as np, sympy as sp, random, time
z=sp.Symbol("z");rng=random.Random(5194001)
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def K(d):return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            v=b*c
            for k,a in enumerate(K(R-i)):f[j+k]+=v*a
    return tuple(f)
@cache
def fg(B,s):
    return calc(B,[(i,fg(i,s),G(B,i,s)) for i in range(B)]) if B else (1,)
def setup(q,s,t,aff):
    @cache
    def ns(D,B,u):
        h=[0]*(min(B,u)+1)
        for e in range(len(h)-1,-1,-1):
            h[e]=G(B,e,s)*G(D-e,u-e,q)-sum(G(b,e,s)*h[b] for b in range(e+1,len(h)))
        assert min(h)>=0
        return tuple(h)
    def flats(J,j):
        return t**(J-j)*G(J-1,j-1,t) if aff else G(J,j,t)
    @cache
    def row(D,B,J):
        rs=[(u,fg(u,s),G(B,u,s)) for u in range(B+1)]
        for u in range(D+1):
            for j in range(1,J+1):
                if u+j==D+J:continue
                v=flats(J,j)*q**((D-u)*j)
                for b,w in enumerate(ns(D,B,u)):
                    if w:rs.append((u+j,f(u,b,j),v*w))
        return rs
    @cache
    def f(D,B,J):return calc(D+J,row(D,B,J))
    def h(D,B,J,R):
        rr=[v for v in row(D,B,J) if v[0]<R]
        return calc(R+1,rr+[(R,calc(R,rr),1)])[1:]
    return h
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    if max(h)>650:return 0
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-7*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
best={};t0=time.time();ct=0
for k in range(400):
    Q=rng.choice([2,4,8,12,16,24,48,96]);divs=[j for j in range(1,Q+1) if Q%j==0]
    t,s=2**rng.choice(divs),2**rng.choice(divs);aff=rng.choice([True,False])
    h=setup(2**Q,s,t,aff)
    for i in range(180):
        R=rng.randrange(5,15);D=rng.randrange(1,R);B=rng.randrange(D+1);J=rng.randrange(R-D,min(R+1,R-D+4))
        g=h(D,B,J,R);v=score(g);ct+=1
        if v>1:print('FOUND',Q,s,t,aff,D,B,J,R,g);raise SystemExit
        if R not in best or v>best[R][0]:best[R]=(v,Q,s,t,aff,D,B,J)
    if time.time()-t0>235:break
print(ct,best)
```
