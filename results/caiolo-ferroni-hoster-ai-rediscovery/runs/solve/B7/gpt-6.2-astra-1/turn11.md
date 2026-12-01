```python
# Parallel connections along a common point, followed by truncation.
# In each component, separate flats containing that point from flats avoiding it.
from functools import cache
from collections import Counter
from itertools import product
from math import comb,log
import numpy as np, random, time

@cache
def qb(n,k,q):
    return 1 if k==0 or k==n else qb(n-1,k-1,q)+q**k*qb(n-1,k,q)

# (rank,kind,parameter); B denotes a Boolean component.
@cache
def sub(K,mode):
    r,s,q=K
    rows=[]
    for j in range(r+1):
        if j==r:
            if mode!='avoid':rows.append((K,1))
            break
        if s=='U':
            n=(comb(q-1,j-1) if j else 0) if mode=='hit' else comb(q-1,j) if mode=='avoid' else comb(q,j)
            A=(j,'P',1)
        else:
            hit=qb(r-1,j-1,q) if j else 0
            avoid=q**j*qb(r-1,j,q)
            n=hit if mode=='hit' else avoid if mode=='avoid' else hit+avoid
            A=(j,s,q)
        if n:rows.append((A,n))
    return rows

@cache
def lower(keys,glue):
    rows=Counter()
    for mode in (('hit','avoid') if glue else ('all',)):
        for t in product(*(sub(K,mode) for K in keys)):
            As=tuple(a for a,n in t)
            if As==keys:continue
            hit=mode=='hit'
            B=tuple(sorted(a for a in As if a[0]>(1 if hit else 0)))
            if hit and not B:B=((1,'P',1),)
            mul=1
            for a,n in t:mul*=n
            rows[B,hit and len(B)>1]+=mul
    return rows
def rank(B,l):
    return sum(a[0] for a in B)-(len(B)-1 if l else 0)

def calc(B,l,k):
    if not k:return (1,),(1,)
    f=[0]*(k+2);h=[0]*(k+1)
    for (C,m),n in lower(B,l).items():
        d=k-rank(C,m)
        if d<=0:continue
        s=n*(-1)**(d+1)
        for t,u in enumerate(full(C,m)[0]):
            v=u*s;f[t]+=v;f[t+d+1]-=v;h[t+d]-=v
    for t in range(1,k+1):f[t]+=f[t-1]
    h=tuple(f[t]+h[t] for t in range(k))
    assert h==h[::-1] and h[0]>0
    return tuple(f[:k+1]),h
@cache
def full(B,l):
    return calc(B,l,rank(B,l))
def gamma(h):
    g=[];d=len(h)-1
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)))
    return g
def quality(g):
    z=[log(v) for v in g];a=(z[0]-z[-1])/(len(g)-1)
    z=[v-z[0]+k*a for k,v in enumerate(z)]
    rr=np.roots(np.exp(np.array(z[::-1])-max(z)))
    if any(v.imag!=0 or v.real>=0 for v in rr):return 0.
    rs=sorted(-rr.real);return min((b-a)/(a+b) for a,b in zip(rs,rs[1:]))
rng=random.Random(9213);start=time.monotonic();best={};n=0
for it in range(2000):
    a=rng.randrange(2,10);b=rng.randrange(2,8)
    ranks=[a,b]+([rng.randrange(2,5)] if rng.random()<.24 else [])
    keys=[]
    for r in ranks:
        kind=rng.choice(['P','P','U']);q=rng.choice([1,2,11,101,2**11,2**41])
        keys.append((r,kind,q if kind=='P' else q+r))
    B=tuple(sorted(keys));r=rank(B,True)
    for k in range(max(5,r-3),r+1):
        h=calc(B,True,k)[1];g=gamma(h);v=quality(g);n+=1
        if not v:print('candidate',k,B,h,g,flush=True);raise SystemExit
        if v<best.get(k,(2,))[0]:best[k]=(v,B)
    if it%20==19:full.cache_clear();lower.cache_clear()
    if time.monotonic()-start>145:break
print('tested',n,'min by rank',sorted(best.items()))
```
