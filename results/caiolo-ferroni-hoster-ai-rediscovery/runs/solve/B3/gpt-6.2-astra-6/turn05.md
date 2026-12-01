```python
from math import comb, log, exp
from functools import lru_cache as memo
from itertools import product
import random, numpy as np
rng=random.Random(926)
@memo(None)
def g(d): return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(a,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c): a[i+j]+=x*y*m
def measure(h):
    if len(h)<3: return 1
    ls=(log(h[0])-log(h[-1]))/(len(h)-1)
    co=[exp(log(x)-log(h[0])+i*ls) for i,x in enumerate(h)]
    a=np.roots(co[::-1])
    if any(abs(x.imag)>abs(x)*1e-6 for x in a): return -1
    a=sorted(-x.real for x in a)
    return min((y-x)/y for x,y in zip(a,a[1:]))
@memo(None)
def types(seq):
    if not seq: return {():1}
    q=seq[-1]
    d={}
    for s,m in types(seq[:-1]).items():
        d[s]=d.get(s,0)+m*q**len(s)
        t=s+(q,) if s else (1,)
        d[t]=d.get(t,0)+m
    return d
@memo(None)
def cone(seq,r,h):
    if not r: return (1,)
    e=r-int(h); out=[0]*(e//2+1)
    for s,m in types(seq).items():
        j=len(s)
        if j<r: add(out,cone(s,j,False),g(e-j),(-1)**(r-j+1)*m)
    return tuple(out)
def go():
    best=(1,None); n=0
    for q in (2,7,257,1000000007):
        for r in range(5,15):
            seqs=product((1,q),repeat=r-1) if r<=10 else (rng.choices((1,q),k=r-1) for _ in range(60))
            for s in seqs:
                seq=(1,*s)
                v=cone(seq,r,True)
                w=measure(v); n+=1
                if w<best[0]: best=w,(seq,r)
                if w<0: return 'candidate',best,v
            cone.cache_clear();types.cache_clear()
    return n,best
print('cones',go(),flush=True)
def nested(blocks):
    # types is a list of (prefix id, number of extra coloops) -> count tables
    T=[{(0,0):1}]; ranks=[0]
    for b,r in blocks:
        new={}
        for (i,s),m in T[-1].items():
            for j in range(min(b,r-1-ranks[i]-s)+1):
                key=i,s+j
                new[key]=new.get(key,0)+m*comb(b,j)
        new[len(T),0]=1; T.append(new); ranks.append(r)
    @memo(None)
    def f(i,s,h):
        r=ranks[i]+s
        if not r: return (1,)
        e=r-int(h); out=[0]*(e//2+1)
        for (a,t),m in T[i].items():
            for j in range(s+1):
                k=r-ranks[a]-j-t
                if k: add(out,f(a,t+j,False),g(k-int(h)),(-1)**(k+1)*m*comb(s,j))
        return out
    return f(len(blocks),0,True)
best=(1,None)
for _ in range(4000):
    r=0; blocks=[]
    for j in range(rng.randint(2,7)):
        k=rng.randint(1,4)
        r+=k
        b=k+rng.choice([1,2,3,7,20,100,10000,1000000])
        blocks.append((b,r))
    v=nested(blocks); w=measure(v)
    if w<best[0]: best=w,blocks
    if w<0: print('candidate',best,v); break
else: print('nested',best)
```
