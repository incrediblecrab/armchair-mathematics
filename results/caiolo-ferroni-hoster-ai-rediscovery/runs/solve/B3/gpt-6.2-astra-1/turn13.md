```python
from functools import lru_cache
from itertools import product
from math import comb, exp, log, prod
import numpy as np
import random

@lru_cache(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

# Parallel connection of projective geometries along a common projective flat,
# then truncate. For a common point the fields may differ.
def gamma(k,ns,qs,r):
    top=(k,)+tuple(ns)
    ids=sorted((u for u in product(*(range(d+1) for d in top)) if sum(u)<r),key=sum)+[top]
    ix={u:j for j,u in enumerate(ids)}
    fs=[]
    m=(r-1)//2
    for u in ids:
        d=sum(u) if u!=top else r
        f=[int(d==0)]+[0]*m
        last=[0]*(m+1)
        for v in product(*(range(h+1) for h in u)):
            e=sum(v)
            if e>=d:continue
            c=G(u[0],v[0],qs[0])*prod(G(x,y,q)*q**((u[0]-v[0])*y)
                                       for x,y,q in zip(u[1:],v[1:],qs))
            g=d-e
            s=c if g%2 else -c
            w=fs[ix[v]]
            acc=0
            for i in range(m+1):
                acc+=w[i]-(w[i-g-1] if i>g else 0)
                f[i]+=s*acc
                if u==top and i>=g:last[i]-=s*w[i-g]
        fs.append(f)
    h=[x+y for x,y in zip(f,last)]
    gam=[]
    for i,hi in enumerate(h):gam.append(hi-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(gam)))
    return gam
def score(g):
    if len(g)==3:return (4*g[0]*g[2]-g[1]**2)/g[1]**2
    v=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(a)-log(g[0])+i*v) for i,a in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots):return max(abs(x.imag/x) for x in roots)
    roots=sorted(roots.real)
    return -min(1-y/x for x,y in zip(roots,roots[1:]))
rng=random.Random(74153);best={}
for it in range(2500):
    r=rng.choice([5,5,6,7,8,9,10,11])
    N=r+rng.choice([0,0,1,2])
    k=rng.choice([1,1,rng.randint(1,N-2)])
    t=rng.randint(2,min(N-k,4))
    cuts=[0]+sorted(rng.sample(range(1,N-k),t-1))+[N-k]
    ns=[b-a for a,b in zip(cuts,cuts[1:])]
    qs=[rng.choice([2,4,16,256,65536]) for _ in ns]
    if k!=1:qs=[qs[0]]*t
    g=gamma(k,ns,qs,r);v=score(g)
    if r not in best or v>best[r][0]:best[r]=(v,k,ns,qs)
    if v>1e-6:
        print("candidate",r,k,ns,qs,g,flush=True)
        break
print(best)
```
