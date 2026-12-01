```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb, prod
import numpy as np, time
start=time.monotonic()
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
# PG subspaces with a common rank-h core and independent quotient spaces
# of dimensions b_i. Rank-h core optionally deleted from the ground set.
def key(d,bs,deleted):
    bs=tuple(sorted(x for x in bs if x))
    if not bs:
        return (0,(),False) if deleted else (d,(),False)
    if not deleted and len(bs)==1:return (d+bs[0],(),False)
    return (d,bs,deleted and d>0)
@cache
def gamma(h,bs,deleted,q):
    if not h and not bs:return (1,),(1,)
    r=h+sum(bs);acc=[[0]*((r-e)//2+1) for e in range(2)]
    for d in range(h+1):
        for js in product(*(range(n+1) for n in bs)):
            if (d,js)==(h,bs) or (deleted and not any(js) and d>0):continue
            s=d+sum(js); t=r-s
            m=(-1)**(t-1)*G(h,d,q)*q**((h-d)*sum(js))*prod(G(n,j,q) for n,j in zip(bs,js))
            a=gamma(*key(d,js,deleted),q)[0]
            for e in (0,1):
                for i,b in enumerate(path(t-e)):
                    v=m*b
                    for j,u in enumerate(a):acc[e][i+j]+=v*u
    return tuple(map(tuple,acc))
def check(p):
    z=np.roots([c/p[0] for c in p[::-1]])
    if max(abs(z.imag))>1.e-6*max(1.,max(abs(z))): return False
    return True
n=0
for r in range(5,27):
    for k in (2,3,4):
        for bs in combinations_with_replacement(range(1,r),k):
            h=r-sum(bs)
            if h<1 or h>10:continue
            if r>=18 and (k==4 or any(x%2 for x in bs)):continue
            for q in (2,8,128):
                for deleted in (True,False):
                    p=gamma(*key(h,bs,deleted),q)[1];n+=1
                    if not check(p):
                        print("candidate",r,h,bs,deleted,q,p,flush=True)
                        raise SystemExit
        if time.monotonic()-start>175:break
    print(r,n,round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>175:break
```
