```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import math
import numpy as np

# Affine-spectral-dimension <= 5, INCLUDING arbitrary binary re-encodings.
# After pinning zero singletons, support contains every e_i. Its affine
# dimension is at least n-1, and if exactly n-1 the support is odd. Thus the
# only case not covered by turn 2 is an odd 6-gate. Restrict its last bit to
# +1: the resulting arbitrary 5-gate h uniquely determines the odd gate.
# Its spectrum is hhat(s) at lift(s)=s + {last bit if |s| is even}.

m = 16
x = np.arange(m)
words = np.arange(65536,dtype=np.int64)
bits = (words[:,None]>>x)&1
H = np.array([[(-1)**((u&v).bit_count()) for v in range(m)] for u in range(m)],
             dtype=np.int16)
W = (1-2*bits).astype(np.int16) @ H
gens = [words ^ 65535]
for i in range(4):
    gens.append(bits[:,x^(1<<i)] @ (1<<x))
for i in range(3):
    d = ((x>>i)^(x>>(i+1)))&1
    gens.append(bits[:,x^(d*(3<<i))] @ (1<<x))
reps = []
done = bytearray(len(words))
for w in range(len(words)):
    if done[w]: continue
    reps.append(w)
    stack = [w]
    done[w] = 1
    while stack:
        u = stack.pop()
        for g in gens:
            v = g[u]
            if not done[v]:
                done[v] = 1
                stack.append(v)
lift = [s + (32 if s.bit_count()%2 == 0 else 0) for s in range(32)]
powers = np.array([1<<s for s in lift],dtype=np.uint64)
im = [np.uint64(sum(1<<s for s in range(64) if s&(1<<i))) for i in range(6)]
D = math.lcm(*range(1,21))

@lru_cache(None)
def rows(ms):
    return tuple(tuple((s>>i)&1 for i in range(6)) for s in range(64) if ms>>s&1)

@lru_cache(None)
def initial(ms):
    R = rows(ms)
    q = tuple(map(sum,zip(*R)))
    assert min(q)>0 and all(D%j == 0 for j in q)
    return tuple(len(R)*(D//j) for j in q)

@lru_cache(None)
def refine(ms,a):
    R = np.asarray(rows(ms))
    q = R.sum(axis=0)
    N = len(R)
    for it in range(1,257):
        q += R[np.argmax(R @ ((np.asarray(a)/q)**2))]
        N += 1
        e = sum(Fraction(N*v*v,1024*int(j)) for v,j in zip(a,q))
        if e <= 1: return it
    return -1

stats = Counter()
fail = set()
for rep in reps:
    h = W[rep]
    for j in range(0,len(W),8192):
        V = W[j:j+8192]
        S = np.column_stack((h+V,h-V))
        # sixth singleton comes from h's empty-set coefficient in five bits
        A = np.abs(S[:,[1,2,4,8,16,0]]).astype(np.int64)
        keep = (A!=0).all(axis=1)
        S,A = S[keep],A[keep]
        if not len(S): continue
        orig = (S!=0) @ powers
        down = orig.copy()
        strict = np.zeros_like(down)
        for i in range(6):
            sub = (down & im[i]) >> (1<<i)
            strict |= sub
            down |= sub
        ms = orig & ~strict
        uni, inv = np.unique(ms,return_inverse=True)
        M = np.array([initial(int(s)) for s in uni],dtype=np.int64)[inv]
        hard = ((A*A*M).sum(axis=1) > 1024*D)
        stats["positive magnitudes"] += len(A)
        stats["uniform"] += int((~hard).sum())
        for s,av in zip(ms[hard],A[hard]):
            key = int(s),tuple(map(int,av))
            k = refine(*key)
            if k<0: fail.add(key)
            else:
                stats["augmented"] += 1
                stats["max extra masks"] = max(k,stats["max extra masks"])
print("4-bit slice orbits",len(reps),"5-bit slice pairs",len(reps)*len(W),
      dict(stats),"maximal families",initial.cache_info().currsize,
      "hard profiles",refine.cache_info().currsize,
      "unresolved distinct profiles",len(fail),sorted(fail)[:4])
```
