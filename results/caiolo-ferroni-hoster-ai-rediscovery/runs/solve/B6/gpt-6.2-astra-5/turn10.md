```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def calc(s,k,l,h,r,p,q):
    # q-cone with kernel PG(l-1,q), base rank-k truncation of PG(s-1,p);
    # principally truncate kernel from rank l to h, then truncate total to r
    G={}
    for i in [*range(k),s]:
        for j in [*range(h),l]:
            last=(i,j)==(s,l); n=min(k,i)+min(h,j)
            if n>=r and not last:continue
            if last:n=r
            if n==0:G[i,j]=(0,[1]);continue
            g=[0]*((n-last)//2+1)
            for (a,b),(m,P) in G.items():
                if a>i or b>j:continue
                d=n-m
                w=ga(i,a,p)*ga(j,b,q)*q**((j-b)*min(a,k))*(1 if d%2 else -1)
                for e,z in enumerate(u(d-last)):
                    v=w*z
                    for f,y in enumerate(P):g[e+f]+=v*y
            G[i,j]=(n,g)
    return G[s,l][1]
def margin(g):
    h=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
best=(1,None);bad=[]
for r in [5,6,7,9,11,13]:
    for k in range(1,r):
        for h in sorted({r-k,r-k+2}):
            for s in [k,k+2,k+5]:
                for l in [h,h+2,h+6]:
                    for p,q in [(2,2),(64,64),(64,4096),(4096,64),(65536,65536)]:
                        g=calc(s,k,l,h,r,p,q); m=margin(g)
                        if m<best[0]:best=m,(s,k,l,h,r,p,q)
                        if m<0:bad.append((m,(s,k,l,h,r,p,q)))
print('best',best,'negative',sorted(bad)[:15])
```
