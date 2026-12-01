```python
from functools import lru_cache
from collections import Counter
from math import comb,log,exp,prod
import numpy as np, random, time
C=lru_cache(None)
@C
def G(n,k,q):
    if k<0 or k>n: return 0
    if not k or k==n: return 1
    if q==1: return comb(n,k)
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# A bouquet of projective geometries with the same distinguished point,
# optionally deleted, together with independent direct-sum PG components.
def bouquet(branches=(),loose=(),deleted=False):
    branches=tuple(sorted((d,q) for d,q in branches if d>1))
    loose=list((d,q if d>1 else 1) for d,q in loose if d)
    if len(branches)==1 and not deleted: loose.extend(branches); branches=()
    return branches,tuple(sorted(loose)),bool(deleted and branches)
def rank(m):
    b,l,_=m
    return sum(d for d,q in l)+(1+sum(d-1 for d,q in b) if b else 0)
@C
def rows(m):
    b,l,h=m
    if l:
        d,q=l[-1]; rest=(b,l[:-1],h)
        z=Counter()
        for u,v in rows(rest):
            for j in range(d+1): z[bouquet(u[0],u[1]+((j,q),),u[2])]+=v*G(d,j,q)
        return tuple(z.items())
    if not b: return ((m,1),)
    # Flats containing the glue point; take quotients by that point independently.
    # Flats avoiding it choose independently a subspace disjoint from the point.
    from itertools import product
    z=Counter()
    for js in product(*(range(d) for d,q in b)):
        n=prod(G(d-1,j,q) for (d,q),j in zip(b,js))
        small=tuple((j+1,q) for (d,q),j in zip(b,js) if j)
        if small: z[bouquet(small,(),h)]+=n
        elif not h: z[bouquet((),((1,1),))]+=n
        loose=tuple((j,q) for (d,q),j in zip(b,js))
        z[bouquet((),loose)]+=n*prod(q**j for (d,q),j in zip(b,js))
    return tuple(z.items())
@C
def hf(m,r):
    if r==0: return (1,),(1,)
    f=[0]*(r+1); h=f.copy()
    for a,v in rows(m):
        k=rank(a)
        if k>=r: continue
        s=(-1)**(r-k-1)*v
        for i,g in enumerate(hf(a,k)[1]):
            h[i]-=s*g
            for j in range(r-k+1): f[i+j]+=s*g
    h=[a+b for a,b in zip(h,f)]
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),tuple(f)
def ev(h):
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(g)))
    if len(g)<3: return 1e4,g,False
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.sort(np.roots([exp(log(a)-log(g[0])+i*scale) for i,a in reversed(list(enumerate(g)))]))
    return min(abs(roots[i]/roots[i+1]-1) for i in range(len(roots)-1)),g,any(abs(z.imag)>1e-6*abs(z) for z in roots)
rng=random.Random(968); start=time.time(); best=(100,None); n=0
while time.time()-start<70 and n<7000:
    b=tuple((rng.randint(2,6),rng.choice([2,3,7,32,257,32768])) for i in range(rng.randint(2,4)))
    m=bouquet(b,(),rng.randrange(2)); r=rng.randint(min(5,rank(m)),rank(m))
    h=hf(m,r)[0]; s,g,bad=ev(h); n+=1
    if s<best[0]: best=s,(m,r,[round(log(v),3) for v in g])
    if bad: print('candidate',m,r,h);break
    if n%80==0: rows.cache_clear();hf.cache_clear()
print(n,best)
```

