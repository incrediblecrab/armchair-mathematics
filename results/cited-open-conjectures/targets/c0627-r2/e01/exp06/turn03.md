```python
from itertools import permutations
from collections import Counter
from math import comb
import numpy as np

# Exhaust all ten-element Boolean supports, using symmetries only for the
# unpadded q=4 test. A coordinate reflection sends its sum s to 20-s.
masks = np.arange(65536, dtype=np.uint32)
weight = np.array([s.bit_count() for s in range(65536)], dtype=np.uint8)
slices = [np.flatnonzero(weight == a) for a in range(11)]
images = np.empty((384, 65536), dtype=np.uint16)
row = 0
for p in permutations(range(4)):
    perm = [sum(((v >> i) & 1) << p[i] for i in range(4)) for v in range(16)]
    for shift in range(16):
        lo, hi = [0], [0]
        for i in range(8):
            lo += [s | (1 << (perm[i] ^ shift)) for s in lo]
            hi += [s | (1 << (perm[i+8] ^ shift)) for s in hi]
        images[row] = (np.array(lo, dtype=np.uint16)[masks & 255] |
                       np.array(hi, dtype=np.uint16)[masks >> 8])
        row += 1
canonical = images.min(axis=0)
vertices = [tuple(i for i in range(16) if (s >> i) & 1) for s in range(65536)]
sizes = np.array([s.bit_count() for s in range(1024)])
subsets = [np.flatnonzero(sizes == i) for i in range(11)]

def q4_batch(C):
    # Multiplicity vector = 1_U + 2*(1 - 1_W). Length 20 iff |U|=2|W|.
    # First digit: XOR(U)=0. Second: XOR(W)=XOR(all) ^ carry(U).
    n = len(C)
    a = np.zeros((n, 1024), dtype=np.uint8)
    b = np.zeros_like(a)
    for i in range(10):
        t = 1 << i
        col = C[:, i:i+1]
        a[:, t:2*t] = a[:, :t] ^ col
        b[:, t:2*t] = b[:, :t] ^ (a[:, :t] & col)
    rid = np.arange(n)[:, None]
    answer = np.full(n, -1, dtype=np.int8)
    for u in range(0, 11, 2):
        ws, us = subsets[u//2], subsets[u]
        available = np.zeros((n, 32), dtype=bool)
        available[rid, a[:, ws]] = True
        good = (a[:, us] == 0) & available[rid, b[:, us] ^ a[:, -1:]]
        answer[(answer < 0) & good.any(axis=1)] = u
    return answer

totals, reps, misses = Counter(), Counter(), []
for a in range(6):
    pool = slices[10-a]
    for A in slices[a]:
        if canonical[A] != A:
            continue
        stab = np.flatnonzero(images[:, A] == A)
        orbit = images[np.ix_(stab, pool)]
        first = orbit.min(axis=0) == pool
        Bs = pool[first]
        stabilizers = (orbit[:, first] == Bs).sum(axis=0)
        weights = (2 if a < 5 else 1) * (384 // stabilizers)
        for t in range(0, len(Bs), 256):
            bb, ww = Bs[t:t+256], weights[t:t+256]
            C = np.array([vertices[A] + tuple(16+i for i in vertices[B]) for B in bb],
                         dtype=np.uint8)
            answer = q4_batch(C)
            for u, f in zip(*np.unique(answer, return_counts=True)):
                u = int(u)
                reps[u] += int(f)
                totals[u] += int(ww[answer == u].sum())
            for ix in np.flatnonzero(answer < 0):
                if len(misses) < 12:
                    misses.append(tuple(map(int, C[ix])))
    print("smaller slice size", a, "cumulative labeled supports", sum(totals.values()),
          "cumulative misses", totals[-1], flush=True)

assert sum(totals.values()) == comb(32, 10)
# Every class counted by minimum |U| is translation invariant on the cube.
# Hence exactly 22/32 of its supports avoid the origin.
assert all(v*22 % 32 == 0 for v in totals.values())
print("minimum odd multiplicities at q=4 (-1 means no unpadded witness)")
print("representatives:", sorted(reps.items()))
print("all labeled supports:", sorted(totals.items()))
print("labeled supports avoiding zero:", sorted((u,v*22//32) for u,v in totals.items()))
print("first exceptional representatives:", misses)
```
