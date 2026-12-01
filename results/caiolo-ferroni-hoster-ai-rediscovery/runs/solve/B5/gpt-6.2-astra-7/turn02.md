```python
from itertools import product
from functools import lru_cache
from math import comb, prod
import numpy as np
import random, time

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

# Component (d,n,q): PG(d-1,q) if q>0, otherwise U(d,n).
@lru_cache(None)
def local(comp,a,b):
    d,n,q=comp
    if q:
        return gauss(b,a,q),gauss(d-a,b-a,q),q**comb(b-a,2)
    down=comb(n if b==d else b,a) if a<b else 1
    up=comb(n-a,b-a) if b<d else 1
    mob=comb(n-a-1,d-a-1) if b==d and a<b else 1
    return down,up,mob

def truncprod(C,r):
    zero=(0,)*len(C)
    types=[u for u in product(*(range(d+1) for d,n,q in C)) if sum(u)<r]
    # Lex order is a linear extension. upper[u] is |mu(u,newtop)|.
    upper={u:0 for u in types}
    h={}
    for v in types:
        j=sum(v)
        p=[0]*max(j,1)
        p[0]=prod(local(c,0,b)[2] for c,b in zip(C,v))
        for u in product(*(range(b+1) for b in v)):
            gap=j-sum(u)
            loc=[local(c,a,b) for c,a,b in zip(C,u,v)]
            m=prod(z[2] for z in loc)
            upper[u]+=(-1)**((r-sum(u)+1+gap)%2)*m*prod(z[1] for z in loc)
            if gap>=2:
                w=m*prod(z[0] for z in loc)
                for k,coef in enumerate(h[u]):
                    for i in range(1,gap): p[k+i]+=w*coef
        h[v]=p
    ans=[upper[zero]]+[0]*(r-1)
    for u in types:
        w=upper[u]*prod(local(c,a,c[0])[0] for c,a in zip(C,u))
        for k,coef in enumerate(h[u]):
            for i in range(1,r-sum(u)): ans[k+i]+=w*coef
    assert ans==ans[::-1]
    return ans

def gamma(h):
    p=h[:]; d=len(p)-1; g=[]
    for i in range(d//2+1):
        a=p[i]; g.append(a)
        for k in range(d-2*i+1): p[i+k]-=a*comb(d-2*i,k)
    assert not any(p)
    return g

def score(g):
    if len(g)<3 or not g[-1]: return 1.
    z=np.sort(np.roots(np.array(g[::-1],dtype=float)/max(g)))
    if np.max(abs(z.imag))>1.e-6: return -1.
    return min(np.diff(z.real)/(-z.real[:-1]))

assert truncprod([(3,4,0)],3)==[3,11,3]
rng=random.Random(82605)
best=(2,None); start=time.monotonic(); count=0
while count<5000 and time.monotonic()-start<70:
    k=rng.choice([2,2,3,4])
    C=[]
    for _ in range(k):
        d=rng.randint(1,6)
        q=rng.choice([0,0,0,2,3,7,23])
        C.append((d,d+rng.choice([0,1,3,12,100,10000]) if not q else d,q))
    if sum(c[0] for c in C)<5: continue
    r=rng.randint(5,min(14,sum(c[0] for c in C)))
    h=truncprod(C,r); g=gamma(h); s=score(g); count+=1
    if s<best[0]: best=(s,(C,r,g))
    if s<0: break
print("Cases:",count,"smallest relative spacing (negative flags a candidate):",best)
```


