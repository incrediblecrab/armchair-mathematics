```python
from math import comb, log, exp, prod
from itertools import product, accumulate
from functools import lru_cache
import random, numpy as np
C=lru_cache(None)
@C
def gb(n,k,q):
    if q==1:return comb(n,k)
    k=min(k,n-k);v=1
    for j in range(1,k+1):v=v*(q**(n-j+1)-1)//(q**j-1)
    return v
@C
def aug(k,ds,qs):
    return calc(k,ds,qs,k+sum(ds),True)
def calc(k,ds,qs,r,augm=False):
    if not r:return (1,)
    p=[0]*(r+augm+1)
    for h in range(k+1):
        for es in product(*(range(d+1) for d in ds)):
            i=h+sum(es)
            if i>=r:continue
            cnt=gb(k,h,qs[0])*prod(gb(d,e,q)*q**((k-h)*e) for d,e,q in zip(ds,es,qs))
            v=cnt*(-1)**(r-i+1)
            for j,b in enumerate(aug(h,es,qs)):
                p[j]+=v*b;p[j+r-i+augm]-=v*b
    return tuple(accumulate(p[:-1]))
def gamma(a):
    d=len(a)-1;b=[]
    for i in range(d//2+1):
        b.append(a[i]-sum(b[j]*comb(d-2*j,i-j) for j in range(i)))
    return b
def score(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=np.roots([exp(log(x)-log(g[0])+i*(log(g[0])-log(g[-1]))/(len(g)-1)) for i,x in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1e-8:return -max(abs(x.imag)/abs(x) for x in roots)
    a=sorted(-x.real for x in roots)
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
best={}
random.seed(123)
for trial in range(1000):
    m=random.choice([2,2,2,3,3,4]);k=random.choice([1,1,1,2,3,4,5,6])
    ds=tuple(random.choices(range(1,7),k=m))
    if not 5<=k+sum(ds)<=21:continue
    qs=tuple(random.choices([2,3,8,101,1024],k=m)) if k==1 else (random.choice([2,3,8,101,1024]),)*m
    r=random.randint(max(5,k+sum(ds)-4),k+sum(ds))
    g=gamma(calc(k,ds,qs,r));s=score(g)
    if r not in best or s<best[r][0]:best[r]=(round(s,6),k,ds,qs,r)
    if s<0:print("candidate",k,ds,qs,r,g,flush=True);break
    if trial%40==0:aug.cache_clear()
print(best)
```
