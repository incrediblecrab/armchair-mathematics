```python
from itertools import combinations_with_replacement, product
from math import comb, prod, factorial
from collections import Counter
import numpy as np

W = list(combinations_with_replacement(range(5), 3))
L = [w for w in W if sum(w) <= 5]
# Fix the distinguished sign to +1. Newton interpolation on the 12 remaining
# bits determines a quintic from its values through layer 5. Conversely every
# such quintic extends oddly: its even part gets multiplied by the extra sign.
def below(w):
    return product(*(range(k + 1) for k in w))

def choose(w, u):
    return prod(comb(a, b) for a, b in zip(w, u))

M = np.zeros((len(W), len(L)), dtype=np.int64)
for j, w in enumerate(W):
    for u in below(w):
        if sum(u) <= 5:
            for v in below(u):
                M[j, L.index(tuple(sorted(v)))] += (
                    choose(w, u) * choose(u, v) * (-1)**(sum(u)-sum(v))
                )
assert np.array_equal(M[[W.index(w) for w in L]], np.eye(len(L), dtype=int))

def multiplicity(w):
    return (6 // prod(factorial(k) for k in Counter(w).values())
            * prod(comb(4, a) for a in w))

objective = np.array([multiplicity(w)*(13-2*sum(w)) for w in W])
assert sum(map(multiplicity, W)) == 4096
scores = Counter()
best, example = -10**9, None
for start in range(0, 1 << len(L), 512):
    ids = np.arange(start, start+512)[:, None]
    signs = 1 - 2*((ids >> np.arange(len(L))) & 1)
    g = signs @ M.T
    ok = g[(abs(g) == 1).all(axis=1)]
    if not len(ok):
        continue
    z = ok @ objective
    scores.update(z.tolist())
    if int(z.max()) > best:
        best, example = int(z.max()), ok[z.argmax()].copy()

# Independent full Walsh transform for an optimizer, including the odd extension.
def val(x):
    if x >> 12:
        return -val(x ^ 8191)
    w = tuple(sorted(((x >> i) & 15).bit_count() for i in (0, 4, 8)))
    return example[W.index(w)]

a = np.array([val(x) for x in range(8192)])
for i in range(13):
    p = a.reshape(-1, 2, 1 << i)
    u, v = p[:, 0].copy(), p[:, 1].copy()
    p[:, 0], p[:, 1] = u+v, u-v
degree = max(int(x).bit_count() for x in np.flatnonzero(a))
assert degree <= 5 and sum(a[1 << i] for i in range(13)) == 2*best
from fractions import Fraction
print("orbits, free values, Boolean extensions:", len(W), len(L), sum(scores.values()))
print("maximum singleton sum:", Fraction(best, 4096), "degree:", degree)
print("number reaching 9/4:", sum(k for s, k in scores.items() if s >= 9216))
print("maximizing g on sorted orbit list:", example.tolist())
```
