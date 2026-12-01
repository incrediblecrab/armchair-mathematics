```python
from math import comb,log
from functools import cache
from itertools import product
from collections import Counter
import numpy as np, sympy as sp,time,random
z=sp.Symbol("z");rng=random.Random(826384)
@cache
def K(d):return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            v=b*c
            for k,a in enumerate(K(R-i)):f[j+k]+=v*a
    return tuple(f)
def setup(q):
    @cache
    def G(n,k):
        if k<0 or k>n:return 0
        if n==k or k==0:return 1
        return G(n-1,k-1)+q**k*G(n-1,k)
    @cache
    def only(m):
        out=[]
        for i in range(m+1):
            for j in range(m-i+1):
                v=G(m,i)*G(m-i,j)*q**(i*j)
                for k in range(m-max(i,j)+1):
                    w=sum(G(j,e)*(-1)**e*q**(e*(e-1)//2+i*(k-e))*G(m-i-e,k-e) for e in range(min(j,k)+1))
                    if w:out.append((i,j,k,v*w))
        return out
    @cache
    def row(t,A):
        out=Counter()
        for u in range(t+1):
            m=t-u
            for i,j,k,w in only(m):
                ds=(i,j,k)
                for extra in product(*(range(v+1) for v in A)):
                    B=tuple(sorted(v+l for v,l in zip(ds,extra)))
                    if (u,B)==(t,A):continue
                    mult=w*G(t,u)
                    for b,d,v in zip(A,ds,extra):mult*=G(b,v)*q**((m-d)*v)
                    out[u,B]+=mult
        return [(2*u+sum(B),f(u,B),w) for (u,B),w in out.items()]
    @cache
    def f(t,A):
        return calc(2*t+sum(A),row(t,A)) if t or any(A) else (1,)
    def h(t,A,R):
        rr=[v for v in row(t,A) if v[0]<R]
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
for q in [2,257,2**32,7]:
    H=setup(q)
    for N in range(5,19):
        for t in range(1,N//2+1):
            n=N-2*t
            for a in range(n//3+1):
                for b in range(a,(n-a)//2+1):
                    A=(a,b,n-a-b)
                    for R in range(max(5,N-5),N+1):
                        g=H(t,A,R);v=score(g);ct+=1
                        if v>1:print('FOUND',q,t,A,R,g);raise SystemExit
                        if R not in best or v>best[R][0]:best[R]=(v,q,t,A)
        if time.time()-t0>235:break
    if time.time()-t0>235:break
print(ct,best)
```
