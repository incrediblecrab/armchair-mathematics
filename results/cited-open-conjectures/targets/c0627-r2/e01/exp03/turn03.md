```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np

v = (-2, -1, 1, 2, 3)
idx = np.arange(3**12, dtype=np.int32)
X = np.array([(idx//3**j)%3 for j in reversed(range(12))], dtype=np.int8)
total = X.sum(axis=0)
hit = total == 15
for i,w in enumerate(v):
    hit &= (X[i]-X[i+5]+X[10]+w*X[11])%3 == 0
hit = hit.reshape((3,)*12)
for i in range(12):
    np.logical_or.accumulate(hit,axis=i,out=hit)
parents = X[:,(total>=19)&~hit.ravel()].T.tolist()

# For f=q/9, the sum of the twelve floor(cap/f) is at least
# ceil((10*q-5-12*(f-1))/f) >= 79. Only refine the unresolved parents.
@lru_cache(None)
def losses(n,budget):
    if n==0:
        return [()]
    return [(x,)+tail for x in range(min(2,budget)+1)
            for tail in losses(n-1,budget-x)]

# A bit j represents an attainable axis length j, with the required residue.
@lru_cache(None)
def axis(a,b,r):
    return tuple(sorted({p+m for p in range(a+1) for m in range(b+1)
                         if (p-m+r)%9==0}))

@lru_cache(maxsize=200000)
def merge(bits, lengths):
    out=0
    for j in lengths:
        out |= bits<<j
    return out

pairs=sorted(product(range(9),repeat=2),key=lambda st:(sum(st),st))
def witness(box):
    a,b,c,d=box[:5],box[5:10],box[10],box[11]
    for s,t in pairs:
        if s>c or t>d: continue
        bits=1
        for i,w in enumerate(v):
            bits=merge(bits,axis(a[i],b[i],(s+w*t)%9))
            if not bits: break
        if bits & (1<<(45-s-t)):
            return s,t
    return None

tested=0
bad=Counter()
representatives={}
for P in parents:
    top=tuple(3*x+2 for x in P)
    for loss in losses(12,sum(top)-79):
        B=tuple(x-y for x,y in zip(top,loss))
        tested+=1
        if witness(B) is None:
            bad[B[-2:]]+=1
            representatives.setdefault(B[-2:],B)
print("refined boxes tested, with witness, without:",tested,tested-sum(bad.values()),sum(bad.values()))
print("residual by floor(9c/q),floor(9d/q):", sorted(bad.items()))
for cd in sorted(bad,key=lambda cd:(-sum(cd),cd))[:8]:
    print("sample unresolved:",representatives[cd])
```
