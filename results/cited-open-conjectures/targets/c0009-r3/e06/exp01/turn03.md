```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

weights = (4,3,4,3,4,3,3)
P = (0,7,1,6,2,5,3,4)
Q = tuple(7-i for i in P)

def red(a,b):
    return (a-b) % 7 in (0,1,6)

def halves(center, a, b):
    for slots in combinations(range(8), 2):
        it = iter((a,)*3 + (b,)*3)
        yield (center,) + tuple(center if i in slots else next(it)
                                for i in range(8)) + (center,)

# The other surviving endpoint word is the image under x -> 4-x mod 7,
# an automorphism preserving both weights and colors.
W = [u + (2,)*4 + v for u in halves(0,6,1) for v in halves(4,3,5)]
assert len(set(W)) == 784
assert all(tuple(w.count(i) for i in range(7)) == weights for w in W)
endpoint_word = (0,6,6,1,1,0,2,2,4,3,3,5,5,4)
assert all(tuple(x for i,x in enumerate(w) if x not in w[:i] or x not in w[i+1:])
           == endpoint_word for w in W)

A = np.array(W, dtype=np.int16).T
delta = (A[:,None,:] - A[None,:,:]) % 7
R = (delta == 0) | (delta == 1) | (delta == 6)
B = ~R
C = np.zeros(len(W), dtype=np.int32)
for i,j,k,l in combinations(range(24),4):
    C += B[i,j] & B[j,k] & B[k,l] & B[l,i]

# L[i,j], H[i,j]: counts on sets with extrema i,j, starting at i,j
# respectively. After traversing the first edge, the next extremum
# z is strictly internal and the orientation of the remaining path flips.
L = H = R.astype(np.int32)
for length in range(3,9):
    L1, H1 = np.zeros_like(L), np.zeros_like(H)
    for i in range(24):
        for j in range(i+length-1,24):
            L1[i,j] = R[i,j] * H[i+1:j,j].sum(axis=0)
            H1[i,j] = R[i,j] * L[i,i+1:j].sum(axis=0)
    L,H = L1,H1
ordinary, reflected = L.sum(axis=(0,1)), H.sum(axis=(0,1))

@lru_cache(None)
def has_local_red(w):
    return any(all(red(s[a],s[b]) for a,b in zip(p,p[1:]))
               for s in combinations(w,8) for p in (P,Q))

triples = [tuple((i+d)%7 for d in range(3)) for i in range(7)]
local = np.array([not any(has_local_red(tuple(t.index(x) for x in w if x in t))
                          for t in triples) for w in W])
blue_free = C == 0
red_free = (ordinary == 0) & (reflected == 0)
print("One endpoint skeleton; its automorphic mate has identical counts.")
print("all / blue-free / local-red-free / blue-free and local-red-free / global-red-free / both:",
      len(W), int(blue_free.sum()), int(local.sum()), int((blue_free & local).sum()),
      int(red_free.sum()), int((blue_free & red_free).sum()))
print("Local-red-free and blue-free orders by (ordinary,reflected):",
      sorted(Counter((int(ordinary[i]),int(reflected[i]))
                     for i in np.flatnonzero(local & blue_free)).items())[:30])
if blue_free.any():
    k = min(np.flatnonzero(blue_free), key=lambda i: ordinary[i]+reflected[i])
    w = W[k]
    print("minimum orientation sum among all blue-free extensions; word:",
          int(ordinary[k]+reflected[k]), ''.join(map(str,w)))
    # Independent exhaustive certificate on this word, including overlap.
    counts = [0,0,0]
    for s in combinations(w,8):
        u,v = (all(red(s[a],s[b]) for a,b in zip(p,p[1:])) for p in (P,Q))
        counts[0] += u
        counts[1] += v
        counts[2] += u and v
    c = sum(not any((red(a,b),red(b,e),red(e,d),red(d,a)))
            for a,b,e,d in combinations(w,4))
    print("direct counts on 735471 eight-sets (ordinary,reflected,overlap)"
          " and 10626 four-sets (blue perimeter):", *counts, c)
    assert (counts[0],counts[1],c) == (ordinary[k],reflected[k],C[k])
```
