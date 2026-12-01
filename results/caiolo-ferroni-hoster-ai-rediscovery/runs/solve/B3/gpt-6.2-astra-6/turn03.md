```python
from math import comb, log, exp
from functools import lru_cache as memo
from itertools import combinations
import numpy as np
@memo(None)
def g(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def add(a,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c):
            a[i+j]+=x*y*m
@memo(None)
def ga(n,k,q):
    if k<0 or k>n: return 0
    if k in (0,n): return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def pts(i,q): return (q**i-1)//(q-1)
@memo(None)
def spanning(i,q,s):
    if s<i or s>pts(i,q): return 0
    return comb(pts(i,q),s)-sum(ga(i,j,q)*spanning(j,q,s) for j in range(i))
@memo(None)
def boolean(d):
    if d==0: return (1,)
    a=[0]*(d//2+1)
    for t in range(d): add(a,boolean(t),g(d-t),(-1)**(d-t+1)*comb(d,t))
    return tuple(a)
@memo(None)
def lf(i,q,k,r,h):
    if r==0: return (1,)
    e=r-int(h)
    a=[0]*(e//2+1)
    for d in range(r):
        b=sum(ga(i,j,q)*spanning(j,q,d) for j in range(max(0,d-k+1),min(d,i)+1))
        v=[b*x for x in boolean(d)]
        j=d-k
        if 0<=j<i and pts(j,q)>=j+k:
            for t,x in enumerate(lf(j,q,k,d,False)): v[t]+=ga(i,j,q)*x
        add(a,v,g(e-d),(-1)**(r-d+1))
    return tuple(a)
def measure(h):
    if len(h)<3: return 1
    # scale the roots locally if the coefficients have extreme size ratios
    ls=(log(h[0])-log(h[-1]))/(len(h)-1)
    co=[exp(log(x)-log(h[0])+i*ls) for i,x in enumerate(h)]
    a=np.roots(co[::-1])
    if any(abs(x.imag)>abs(x)*1e-6 for x in a): return -1
    a=sorted(-x.real for x in a)
    return min((y-x)/y for x,y in zip(a,a[1:]))
best=(1,None); n=0
for q in (2,3,7,31,257):
    for i in [3,4,5,6,7,8,10,12,16,20,30,50]:
        for k in (1,2,3,4,5,8,12,20):
            for r in sorted(set([5,7,min(i+k,pts(i,q),22),min(i+k,pts(i,q),i//2+k+1,22)])):
                if r>min(i+k,pts(i,q)): continue
                v=lf(i,q,k,r,True)
                w=measure(v); n+=1
                if w<best[0]: best=w,(q,i,k,r)
                if w<0: print('candidate',best,v); quit()
print('lifts',n,best,flush=True)
@memo(None)
def flattypes(mask,q):
    # dictionary of (restricted shell mask, cardinality of pivot set) : count
    dic={(0,0):1}
    for i in range(mask.bit_length()):
        new=dic.copy()
        for (m,j),v in dic.items():
            key=(m+(((mask>>i)&1)<<j),j+1)
            new[key]=new.get(key,0)+v*q**(i-j)
        dic=new
    return [(m,j,v) for (m,j),v in dic.items() if m.bit_length()==j]
@memo(None)
def ff(mask,q,r,h):
    if not r: return (1,)
    e=r-int(h); a=[0]*(e//2+1)
    for m,j,v in flattypes(mask,q):
        if j<r: add(a,ff(m,q,j,False),g(e-j),(-1)**(r-j+1)*v)
    return tuple(a)
best=(1,None); n=0
import random
rng=random.Random(44)
for q in (2,3,7,31,257):
    for d in range(5,15):
        masks=range(1<<(d-1),1<<d) if d<=8 else {(1<<(d-1))+rng.randrange(1<<(d-1)) for _ in range(28)}
        for mask in masks:
            for r in {d,max(5,d-2),max(5,d//2)}:
                v=ff(mask,q,r,True); w=measure(v); n+=1
                if w<best[0]: best=w,(q,d,bin(mask),r)
                if w<0: print('candidate shell',best,v); quit()
    flattypes.cache_clear(); ff.cache_clear()
print('shells',n,best)
```
