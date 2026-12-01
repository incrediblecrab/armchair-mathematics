```python
from math import comb, log, exp
from functools import lru_cache
import random,time,sympy as sp

@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    k=min(k,n-k)
    a=b=1
    for i in range(k):
        a*=q**(n-i)-1;b*=q**(i+1)-1
    return a//b

@lru_cache(None)
def weights(t):
    return [(-1)**j*comb(t-j,j) for j in range(t//2+1)]
def row(k,last,it):
    g=[0]*((k-last)//2+1)
    for d,v,P in it:
        if not v:continue
        t=k-d
        for j,c in enumerate(weights(t-last)):
            w=v*c*(1 if t%2 else -1)
            for i,b in enumerate(P):g[i+j]+=w*b
    return tuple(g)
@lru_cache(None)
def pg(k,q):
    return row(k,False,[(d,ga(k,d,q),pg(d,q)) for d in range(k)]) if k else (1,)

@lru_cache(None)
def span(i,j,t,q):
    return ga(j*t,i,q)-sum(ga(j,h,q**t)*span(i,h,t,q) for h in range(j))
def higgs(n,t,q,k,r):
    Q=q**t
    G={}
    for h in range(n+1):
        last=h==n;d=r if last else h+k
        if not last and (h*t-h<k or d>=r):continue
        terms=[(i, sum(ga(h,j,Q)*span(i,j,t,q) for j in range(max(0,i-k+1),min(h,i)+1)),pg(i,q)) for i in range(d)]
        terms.extend((j+k,ga(h,j,Q),P) for j,P in G.items())
        G[h]=row(d,last,terms)
    return G[n]
def test(P):
    a=[log(c) for c in P];d=len(P)-1;z=[a[i]-a[i+1] for i in range(d)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    T=sorted(set(t+j/8 for t in z for j in range(-24,25)))
    v=[f(t) for t in T]
    if sum(x*y<0 for x,y in zip(v,v[1:]))==d:return 0
    p=sp.Poly.from_list(P[::-1],sp.Symbol('t')).sqf_part()
    return -1 if p.count_roots(-sp.oo,0)<p.degree() else 0
rng=random.Random(44);best=(2,None);start=time.monotonic()
for it in range(6000):
    r=rng.choice([5,6,7,9,11,13,15,19]);t=rng.choice([2,3,4,7,11]);q=rng.choice([2,3,8,64,256])
    n=rng.randrange(max(1,(r+t-1)//t),r+4);k=rng.randrange(max(1,r-n),min(r,(t-1)*n)+1)
    par=n,t,q,k,r;g=higgs(*par);v=test(g)
    if v<best[0]:best=v,par
    if v<0:print('candidate',best,g);break
    if time.monotonic()-start>100:break
print(it,best)
```
