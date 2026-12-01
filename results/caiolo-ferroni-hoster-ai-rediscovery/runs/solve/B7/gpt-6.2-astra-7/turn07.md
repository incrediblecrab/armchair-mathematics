```python
# A q-cone is representable: lift each old point into all q points
# over it under projection from an apex, and include the apex.
# q=1 in this computation means adjoining a coloop, not a finite field.
from functools import lru_cache
from math import comb
import random, numpy as np, time
@lru_cache(None)
def transform(r):
    # r is the NEW rank. At each chain, split before the first flat
    # containing the apex; the rest project to ranks one lower.
    n=1<<(r-1); out=[([],[]) for _ in range(r)]
    for s in range(n):
        low=0
        for j in [0]+[i+1 for i in range(r-1) if s>>i&1]:
            if j:low|=1<<(j-1)
            t=(low|((s^low)>>1))&((1<<(r-2))-1)
            out[j][0].append(s);out[j][1].append(t)
    return [(np.array(x),np.array(y)) for x,y in out]
def step(a,q,r):
    b=np.zeros(1<<(r-1),dtype=object)
    for j,(s,t) in enumerate(transform(r)):
        b[s]+=q**j*a[t]
    return b
@lru_cache(None)
def mask(r):
    return [[(1<<(r-1))-1-s for s in range(1<<(r-2)) if s.bit_count()==k and not(s&s<<1)] for k in range((r-1)//2+1)]
def gamma(a,r):
    b=a.copy()
    for j in range(r-1):
        v=b.reshape((-1,2,1<<j));v[:,1,:]-=v[:,0,:]
    return [int(sum(b[ix])) for ix in mask(r)]
def score(g):
    z=sorted(np.roots([c/max(g) for c in g[::-1]]),key=lambda t:t.real)
    if any(abs(v.imag)>1e-7*abs(v) for v in z):return -1
    return min((abs((b-a)/(a+b)) for a,b in zip(z,z[1:])),default=1)
rng=random.Random(384798); cnt=0
for r in [5,6,7,8,9,10,11,12]:
    best=(2,None)
    for trial in range(550 if r<=10 else 250):
        a=np.array([1],dtype=object);p=[];power=1
        for k in range(2,r+1):
            if rng.randrange(3)==0:q=1
            else:
                power=min(256,power*rng.choice([1,1,1,2,4,8]));q=2**power
            a=step(a,q,k);p.append(q)
        g=gamma(a,r);s=score(g)
        if s<0 or min(g)<=0:
            import sympy as sp
            f=sp.Poly.from_list(g[::-1],gens=sp.Symbol("x"))
            if sum(m for _,m in f.intervals())<f.degree():print("COUNTEREXAMPLE",p,g,flush=True);raise SystemExit
        if s<best[0]:best=s,p
        cnt+=1
    print(r,best,flush=True)
print(cnt)
```
