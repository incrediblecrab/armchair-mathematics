```python
from math import comb,log,exp,prod
from functools import lru_cache
import random
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def row(k,last,it):
    g=[0]*((k-last)//2+1)
    for d,v,P in it:
        if not v:continue
        t=k-d;v*=1 if t%2 else -1
        for j,c in enumerate(u(t-last)):
            w=v*c
            for i,b in enumerate(P):g[i+j]+=w*b
    return tuple(g)
@lru_cache(None)
def F(k,n,p):
    if k==0:return (1,)
    return row(k,False,[(d,ga(n,d,p),F(d,d,p)) for d in range(k)])
def cone(k,n,p,l,h,m,b,q,r):
    # Kernel rank l, retained points in kernel form rank-h trunc(PG(m-1,b)).
    # Nonkernel: all lifts of points in rank-k trunc(PG(n-1,p)).
    # Accumulate F* over flats of each type, avoiding fractional averages.
    G=[]
    for i in range(1,k+1):
        for j in range(l+1):
            last=(i,j)==(k,l);d=i+j
            if d>=r and not last:continue
            if last:d=r
            def up(a,e):
                # base rank-a fixed flat to rank-i, kernel e-space to j-space
                base=1 if i==k else ga(n-a,i-a,p)
                return base*ga(l-e,j-e,q)*q**((l-j)*(i-a))
            it=[(e,up(0,e)*(ga(m,e,b) if e<h else 1),F(e,m if e==h else e,b)) for e in range(min(j,h)+1) if e<d]
            it.extend((a+e,up(a,e),P) for a,e,P in G if a<=i and e<=j)
            G.append((i,j,row(d,last,it)))
    return G[-1][-1]
def margin(P):
    a=[log(c) for c in P];d=len(P)-1;z=[a[i]-a[i+1] for i in range(d)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    T=sorted(set(t+j/24 for t in z for j in range(-96,97)))
    v=[f(t) for t in T]
    return -1 if sum(x*y<0 for x,y in zip(v,v[1:]))<d else 0
rng=random.Random(301);best=(2,None)
for _ in range(10000):
    r=rng.choice([5,6,7,9,11,13,15]); k=rng.randrange(1,r+1);l=rng.randrange(max(1,r-k),r+1);h=rng.randrange(l+1)
    q=rng.choice([2,4,16,256,65536]);p,b=rng.choices([1,2,q],k=2)
    n=k+rng.choice([0,2,6]);m=h+rng.choice([0,2,6])
    par=k,n,p,l,h,m,b,q,r;g=cone(*par)
    if min(g)<=0:continue
    v=margin(g)
    if v<best[0]:best=v,par
    if v<0:print('target',best,g);break
print(best)
```
