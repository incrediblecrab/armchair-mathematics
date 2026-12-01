```python
from math import comb, exp, log
from functools import lru_cache
import random, time
import numpy as np

# A saturated chain type is the sequence of sizes of its successive layers.
# Cone: lifts of a nonvertical flag up to rank k are graphs of functionals.
# Generic lift: give each of m copies of each point a generic last coordinate,
# and adjoin the vertical point. Nonvertical flats project to independent sets.
def lift(types,m,generic):
    out={}
    for b,w in types.items():
        wt=w; s=0
        for k in range(len(b)+1):
            head=(1,)*k if generic else b[:k]
            z=head+(1+m*s-sum(head),)+tuple(m*u for u in b[k:])
            out[z]=out.get(z,0)+wt
            if k<len(b):
                wt*=m*(b[k] if generic else 1); s+=b[k]
    return out

@lru_cache(None)
def transform(r):
    n=2**(r-1)
    w=np.zeros(((r-1)//2+1,n))
    for s in range(n//2):
        if not s&(s<<1): w[s.bit_count(),n-1-s]+=1
    for i in range(r-1):
        for m in range(n):
            if not m&(1<<i): w[:,m]-=w[:,m|(1<<i)]
    return w

@lru_cache(None)
def plan(r):
    # A mask ends the blocks where ranks have been retained.
    return [[(m.bit_length(),m) for m in range(1<<j)] for j in range(r)]

def calc(types):
    r=len(next(iter(types)))
    B=np.array(list(types),dtype=float)
    mx=max(types.values())
    ww=np.array([v/mx for v in types.values()])
    p=np.cumsum(B,axis=1)
    # block probability of this particular chain refining a partial chain:
    # greedily choose a random new point at each omitted rank.
    seg={}
    for j in range(1,r+1):
        a=np.ones(len(B)); seg[j-1,j]=a
        for i in range(j-2,-1,-1):
            a=a*B[:,i]/(p[:,j-1]-(p[:,i-1] if i else 0)) if False else a*B[:,i]/B[:,i:j].sum(axis=1)
            seg[i,j]=a
    tail=[np.ones(len(B))]; f=[]
    for m in range(1<<(r-1)):
        j=m.bit_length()
        if m:
            old=m^(1<<(j-1))
            tail.append(tail[old]*seg[old.bit_length(),j])
        f.append(ww@(tail[m]*seg[j,r]))
    return transform(r)@f

def measure(g):
    if min(g)<=0: return 1.0 # floating cancellation: not treated as evidence
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    z=np.sort(np.roots((g/g[0]*scale**np.arange(len(g)))[::-1]))
    if max(abs(z.imag))>1.e-7*max(1,max(abs(z.real))): return -1
    return min(np.diff(z.real)/-z.real[:-1])

rng=random.Random(31005); start=time.monotonic(); best=(2,None); count=0
while time.monotonic()-start<70 and count<8000:
    d=rng.randint(2,7)
    a=rng.choice([1,2,3,7,31,127,1021])
    if a==1: b=(1,)*(d-1)+(rng.choice([1,2,10,200]),)
    else: b=tuple(a**i for i in range(d))
    types={b:1}; ops=[]
    for j in range(rng.randint(1,min(4,10-d))):
        generic=rng.random()<.45
        m=rng.choice([1,2,3,7,16,128,1024])
        ops.append((m,"generic" if generic else "linear"))
        types=lift(types,m,generic)
    if d+len(ops)<5: continue
    g=calc(types); s=measure(g); count+=1
    if s<best[0]: best=s,(b,ops,(g/g[0]).tolist())
    if s<0: break
print("Tested",count,"chain-type constructions; minimum relative gap:",best)
```

