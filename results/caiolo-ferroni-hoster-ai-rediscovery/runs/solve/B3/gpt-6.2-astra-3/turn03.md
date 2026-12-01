```python
from functools import cache
from math import comb
from itertools import product
import numpy as np
@cache
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache
def weights(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,aug=0):
    r=len(B)
    if r==0:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(weights(d+aug)):
                p[j+k]+=(-1)**d*c*b
    return tuple(p)
# Components: (ambient rank, q=1 binomial or q>1 Gaussian, capped rank).
@cache
def calc(parts,r):
    if r==0:return (1,),(1,)
    B=[[0]*(i//2+1) for i in range(r)]
    for js in product(*(range(min(cap,r-1)+1) for n,q,cap in parts)):
        i=sum(js)
        if i>=r:continue
        minor=[]
        c=1
        for j,(n,q,cap) in zip(js,parts):
            if j==0:continue
            if j==cap:minor.append((n,q,cap))
            else:
                c*=ga(n,j,q)
                minor.append((j,q,j))
        for j,b in enumerate(calc(tuple(sorted(minor)),i)[1]):B[i][j]+=c*b
    return top(B),top(B,1)
import random
random.seed(317)
best={}
for r in range(5,13):
    for _ in range(350):
        parts=[]
        for _ in range(random.choice((2,2,2,3))):
            cap=random.randrange(1,r+1)
            q=random.choice((1,1,1,2,3,7,31,257))
            n=random.randint(cap,min(60,cap+20)) if q==1 else random.randint(cap,cap+3)
            parts.append((n,q,cap))
        if sum(v[-1] for v in parts)<r:continue
        p=calc(tuple(sorted(parts)),r)[0]
        if len(p)==3:metric=1-4*(p[0]*p[2]/p[1]**2)
        else:
            s=p[0]/p[1]
            roots=np.roots([c/p[0]*s**j for j,c in reversed(list(enumerate(p)))])
            metric=min(abs(np.diff(np.sort(roots)))/(1+abs(np.sort(roots)[:-1]))) if max(abs(roots.imag))<1e-8 else -max(abs(roots.imag))
        if r not in best or metric<best[r][0]:best[r]=(metric,parts,p)
        if metric<0:break
    print(r,best[r],flush=True)
    if best[r][0]<0:break
```

