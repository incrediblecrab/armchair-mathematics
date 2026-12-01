```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def glue(k,s,a,m,r,q,n,base):
    # PG(k-1,q) and a q-cone over a rank-a base with kernel contained
    # in the first PG, of dimension s. Globally truncate to rank r.
    # (b,i,j): quotient-base rank, intersection with S, image in K/S.
    G={}
    for b in range(a+1):
        for i in range(s+1):
            for j in range(k-s+1):
                last=(b,i,j)==(a,s,k-s)
                d=b+i+j
                if d>=r and not last:continue
                if d==0:G[b,i,j]=(0,(1,));continue
                if last:d=r
                P=[0]*((d-last)//2+1)
                for (e,f,h),(t,A) in G.items():
                    if e>b or f>i or h>j:continue
                    N=(comb(n if b==a and e<b else b,e) if base==0 else ga(n if b==a and e<b else b,e,base))
                    N*=ga(i,f,q)*ga(j,h,q)*q**((i-f)*(h+e))
                    g=d-t;N*=1 if g%2 else -1
                    for y,v in enumerate(u(g-last)):
                        w=v*N
                        for z,c in enumerate(A):P[y+z]+=w*c
                G[b,i,j]=(d,P)
    return G[a,s,k-s][1]
def margin(P):
    a=[log(c) for c in P];d=len(P)-1;z=[a[i]-a[i+1] for i in range(d)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    T=sorted(set(t+j/16 for t in z for j in range(-48,49)))
    v=[f(t) for t in T]
    return -1 if sum(x*y<0 for x,y in zip(v,v[1:]))<d else 0
rng=random.Random(301);best=(2,None)
for _ in range(5000):
    r=rng.choice([5,6,7,9,11,13]); k=rng.randrange(2,r+2);s=rng.randrange(1,k)
    a=rng.randrange(max(1,r-k),r+1);q=rng.choice([2,4,16,256,65536])
    base=rng.choice([0,2,q]);n=rng.choice([a,a+3,a+12,max(a,q if not base else 2*a)])
    g=glue(k,s,a,0,r,q,n,base);v=margin(g)
    if v<best[0]:best=v,(k,s,a,r,q,n,base)
    if v<0:print('candidate',best,g);break
print(best)
```
