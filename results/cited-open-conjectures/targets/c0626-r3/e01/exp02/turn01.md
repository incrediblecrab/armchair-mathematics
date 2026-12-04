```python
from itertools import product
from math import comb
import numpy as np

q = 4
# Split by the last cube coordinate. In each square, sum(d) must
# be divisible by q. Record (sum(d)/q mod 2, sum(d*x1), sum(d*x2)).
square = list(product(range(2), repeat=2))
shape = (q,) * 8  # capacities interleaved A0,B0,...,A3,B3
reach = np.zeros(shape, dtype=np.uint32)
mate = np.zeros_like(reach)

def bit(p, a, b):
    return np.uint32(1 << (p*q*q + (a % q)*q + b % q))

for d in product(range(1-q, q), repeat=4):
    h = sum(d)
    if h % q:
        continue
    p = (h // q) % 2
    a, b = (sum(v*x[j] for v, x in zip(d, square)) for j in range(2))
    need = tuple(c for v in d for c in (max(v, 0), max(-v, 0)))
    reach[need] |= bit(p, a, b)
    mate[need] |= bit(1-p, -a, -b)

# A profile permits exactly those imbalances whose minimum requirements
# it dominates coordinatewise. Take the inclusive prefix union on each axis.
for table in (reach, mate):
    for axis in range(8):
        np.bitwise_or.accumulate(table, axis=axis, out=table)

size = sum(np.indices(shape, sparse=True, dtype=np.int16)).ravel()
reach, mate = reach.ravel(), mate.ravel()
keep = (reach & bit(1, 0, 0)) == 0  # otherwise this half already hits the target
print("half profiles:", len(size), "not already hitting target:", int(keep.sum()))

def groups(table):
    out = {}
    for t in range(8*(q-1)+1):
        ids = np.flatnonzero(keep & (size == t))
        masks, ix, counts = np.unique(table[ids], return_index=True, return_counts=True)
        out[t] = masks, counts, ids[ix]
    return out

left, right = groups(reach), groups(mate)

def decode(i):
    return tuple(map(int, np.unravel_index(i, shape)))

def profile_count(t):
    return sum((-1)**j * comb(16, j) * comb(t-q*j+15, 15)
               for j in range(min(t//q, 16)+1))

for total in (25, 24):
    misses = 0
    example = None
    for t in range(max(0, total-24), min(24, total)+1):
        L, lc, li = left[t]
        R, rc, ri = right[total-t]
        for m, n, i in zip(L, lc, li):
            disjoint = (R & m) == 0
            misses += int(n) * int(rc[disjoint].sum())
            if example is None and disjoint.any():
                example = decode(i), decode(ri[np.flatnonzero(disjoint)[0]])
    print("cube total:", total, "ordered profiles:", profile_count(total),
          "target-omitting profiles:", misses)
    if example is not None:
        print("first omission, interleaved (A,B) in square order", square,
              "for x3=0 then x3=1:", example)
        states = {(0, 0, 0, 0)}
        layers = [1]
        for z, half in enumerate(example):
            for (x, y), A, B in zip(square, half[::2], half[1::2]):
                states = {((h+d) % (2*q), (a+d*x) % q, (b+d*y) % q, (c+d*z) % q)
                          for h, a, b, c in states for d in range(-B, A+1)}
                layers.append(len(states))
        print("independent eight-layer DP sizes:", layers,
              "target reachable:", (q, 0, 0, 0) in states)
```
