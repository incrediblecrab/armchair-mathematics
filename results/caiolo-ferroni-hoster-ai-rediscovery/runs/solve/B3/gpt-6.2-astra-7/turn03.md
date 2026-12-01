```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product
import numpy as np, random
C=lru_cache(None)
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    k=min(k,n-k)
    a=1
    for j in range(1,k+1):a=a*(q**(n-j+1)-1)//(q**j-1)
    return a
@C
def lows(c):
    d,n,q=c
    return [(None,1)] + [((i,i,q),gb(n,i,q)) for i in range(1,d)] + [(c,1)]
@C
def subtypes(cs):
    out={}
    for row in product(*(lows(c) for c in cs)):
        t=tuple(sorted(c for c,m in row if c))
        if t==cs: continue
        v=1
        for c,m in row:v*=m
        out[t]=out.get(t,0)+v
    return out
@C
def aug(cs):
    if not cs:return (1,)
    return compute(cs,sum(c[0] for c in cs),True)
def compute(cs,r,augmented=False):
    a=[0]*(r+augmented+1)
    for t,m in subtypes(cs).items():
        i=sum(c[0] for c in t)
        if i>=r:continue
        h=r-i+augmented
        s=(-1)**(r-i+1)*m
        for j,x in enumerate(aug(t)):
            a[j]+=s*x
            a[j+h]-=s*x
    from itertools import accumulate
    return tuple(accumulate(a[:-1]))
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
random.seed(7352)
best=[None]*15
for trial in range(5000):
    k=random.choice([1,2,2,2,3,3,4])
    ds=random.choices(range(1,11),k=k)
    if sum(ds)<5 or sum(ds)>21:continue
    cs=tuple(sorted((d,d+random.choice([0,0,1,5,21]), random.choice([1,1,2,7,31,1024])) for d in ds))
    r=random.randint(5,min(sum(ds),14))
    g=gamma(compute(cs,r))
    s=score(g)
    if best[r] is None or s<best[r][0]:best[r]=(s,cs,r)
    if s<0:
        print("candidate",cs,r,g,flush=True)
        break
    if trial%100==0:subtypes.cache_clear();aug.cache_clear()
print(best)
```
