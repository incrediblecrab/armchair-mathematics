```python
from math import comb, log, exp
from functools import cache
import numpy as np

@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

@cache
def geom(n,r,q):
    if r==0:return (1,), (1,)
    f=[0]*(r+1);h=[0]*r
    for j in range(r):
        m=(-1)**(r-j+1)*G(n,j,q)
        for i,a in enumerate(geom(j,j,q)[0]):
            v=a*m
            for k in range(i,i+r-j):h[k]+=v
            f[i+r-j]+=v
    for i,a in enumerate(h):f[i]+=a
    return tuple(f),tuple(h)

def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
def margin(g):
    if min(g)<=0:return -2
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep)

best={}
for r in range(5,24):
 for q in [1,2,7,257,2**20]:
  for n in [r+2,2*r,3*r]:
    H=geom(n,r,q)[1]
    normal=geom(r-1,r-1,q)[0]; total=G(n,r-1,q)
    for s in [r,r+1,n-1]:
        hs=geom(s,r-1,q)[0]; normal_count=G(s,r-1,q)
        diff=[v-normal_count*w for v,w in zip(hs,normal)]
        # Relax the packing constraint to all coverage fractions.
        # Keep rational values exactly by clearing denominators.
        for A,B in [(0,1),(1,3),(9,10),(999,1000),(10**12-1,10**12),(1,1)]:
            v=[B*normal_count*x+A*total*y for x,y in zip(H,diff)]
            g=gamma(v); m=margin(g)
            if r not in best or m<best[r][0]:best[r]=(m,(q,n,s,A,B))
            if m<0:print("packing relaxation",r,q,n,s,A,B,"margin",m);raise SystemExit
print(best)
```
