```python
from math import comb,log
from functools import cache
import numpy as np, sympy as sp, random, time
z=sp.Symbol("z");rng=random.Random(855191)
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if n==k or k==0:return 1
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
def setup(q,s,t1,t2):
    def w(N,j,t):
        if j==0:return 1
        return G(N,j,t) if t>0 else G(N-1,j-1,-t)*(-t)**(N-j)
    @cache
    def ns(D,B,u):
        h=[0]*(min(B,u)+1)
        for e in range(len(h)-1,-1,-1):
            h[e]=G(B,e,s)*G(D-e,u-e,q)-sum(G(b,e,s)*h[b] for b in range(e+1,len(h)))
        return tuple(h)
    @cache
    def small(B,J):
        row=[(0,(1,),1)]
        for k in range(1,J+1):
            for b in range(B+1):
                if b+k==B+J:continue
                row.append((b+k,small(b,k),w(J,k,t2)*G(B,b,s)*s**((B-b)*k)))
        return calc(B+J,row)
    @cache
    def row(D,B,I,J):
        out=[(0,(1,),1)]
        for k in range(1,J+1):
            for b in range(B+1):
                out.append((b+k,small(b,k),w(J,k,t2)*G(B,b,s)*s**((B-b)*k)))
        for u in range(D+1):
            for b,v in enumerate(ns(D,B,u)):
                if not v:continue
                for i in range(1,I+1):
                    a=v*w(I,i,t1)*q**((D-u)*i)
                    for j in range(J+1):
                        if u+i+j==D+I+J:continue
                        out.append((u+i+j,f(u,b,i,j),a*w(J,j,t2)*s**((B-b)*j)))
        return out
    @cache
    def f(D,B,I,J):return calc(D+I+J,row(D,B,I,J))
    def h(D,B,I,J,R):
        rr=[v for v in row(D,B,I,J) if v[0]<R]
        return calc(R+1,rr+[(R,calc(R,rr),1)])[1:]
    return h
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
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
    S=rng.choice(divs);T=rng.choice(divs);V=rng.choice([j for j in divs if S%j==0]);q,s=2**Q,2**S
    t1=rng.choice([-1,1])*2**T;t2=rng.choice([-1,1])*2**V
    H=setup(q,s,t1,t2)
    for i in range(100):
        N=rng.randrange(5,16);D=rng.randrange(1,N-1);B=rng.randrange(D+1);I=rng.randrange(1,N-D);J=N-D-I;R=rng.randrange(max(5,N-3),N+1)
        g=H(D,B,I,J,R);v=score(g);ct+=1
        if v>1:print('FOUND',q,s,t1,t2,D,B,I,J,R,g);raise SystemExit
        if R not in best or v>best[R][0]:best[R]=(v,q,s,t1,t2,D,B,I,J)
    if time.time()-t0>235:break
print(ct,best)
```
