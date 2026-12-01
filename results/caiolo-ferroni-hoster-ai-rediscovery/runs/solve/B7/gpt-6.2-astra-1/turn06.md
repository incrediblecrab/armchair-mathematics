```python
from math import comb, log
from functools import cache
import numpy as np
@cache
def qb(n,k,q):
    return 1 if k==0 or k==n else qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
def compute(rows):
    F=[[1]]
    for r,counts in enumerate(rows,1):
        f=[0]*(r+1);h=[0]*(r+1)
        for j,m in enumerate(counts):
            d=r-j;s=(-1)**(d+1)*m
            for k,v in enumerate(F[j]):
                v*=s
                for t in range(k,k+d+1):f[t]+=v
                h[k+d]-=v
        h=[a+b for a,b in zip(h,f)][:-1]
        F.append(f)
    return h
def gam(h):
    g=[];d=len(h)-1
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)))
    return g
def roots(g):
    z=[log(v) for v in g]
    a=(z[0]-z[-1])/(len(g)-1)
    z=[v-z[0]+k*a for k,v in enumerate(z)]
    return sorted(np.roots(np.exp(np.array(z[::-1])-max(z))),key=lambda v:v.real)
for r in [5,8,12,16,20]:
    for q in [1,2,7,1009]:
        h=compute([[qb(t,j,q) for j in range(t)] for t in range(1,r+1)])
        g=gam(h); rr=roots(g); qual=min(abs((a-b)/(a+b)) for a,b in zip(rr,rr[1:]))
        print(r,q,round(qual,5), 'scaled roots',np.round(rr,3) if r<=8 else (round(rr[0].real,3),round(rr[-1].real,3)))
```

