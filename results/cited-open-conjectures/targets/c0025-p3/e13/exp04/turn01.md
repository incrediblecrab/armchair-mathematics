```python
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod
from shutil import which
import numpy as np

# Torus coordinates are the values of the four simple roots, additively mod p.
A = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]], dtype=np.int64)
I = np.eye(4, dtype=np.int64)
gens = []
for i in range(4):
    s = I.copy()
    s[:, i] -= A[i]
    gens.append(s)

mats = [I]
seen = {I.tobytes()}
for m in mats:
    for s in gens:
        n = s @ m
        if n.tobytes() not in seen:
            seen.add(n.tobytes())
            mats.append(n)
W = np.stack(mats)
roots = np.unique(W.reshape(-1,4), axis=0)
assert len(W) == 1152 and len(roots) == 48

# Exact det(2w-I), the order of the associated rational maximal torus.
M = 2*W-I
det = np.zeros(len(W), dtype=np.int64)
for v in permutations(range(4)):
    sign = (-1)**sum(v[i] > v[j] for i in range(4) for j in range(i+1,4))
    det += sign*np.prod(M[:,range(4),v], axis=1)
det = np.abs(det)
assert np.all(det % 2 == 1)

G = 2**24 * prod(2**d-1 for d in (2,6,8,12))
K = 2**12 * (2**4-1) * prod(2**(2*i)-1 for i in (1,2,3))
H = 6*K
print("G, H, degree, installed GAP:", G, H, G//H, which("gap"))
assert G % H == 0
for p in (7,13,17):
    seen = set()
    rows = []
    for t in product(range(p), repeat=4):
        if t in seen or not any(t):
            continue
        images = (W @ np.array(t)) % p
        seen.update(map(tuple, images.tolist()))
        mask = np.all((2*images) % p == t, axis=1)
        if not mask.any():
            continue
        vanishing = int(np.count_nonzero((roots @ t) % p == 0))
        c2 = 2**(vanishing//2)
        torus_counts = Counter(map(int, det[mask]))
        # In C_G(t), average the reciprocal torus orders over its Weyl
        # Frobenius coset. By the rational torus count this equals c2^2/c.
        mass = sum(Fraction(k,d) for d,k in torus_counts.items()) / int(mask.sum())
        c = c2*c2 / mass
        assert c.denominator == 1 and G % int(c) == 0
        rows.append((t, vanishing, int(c), sorted(torus_counts.items())))
    print("order", p, "(representative, vanishing roots, |C_G|, torus histogram):", rows)
    print("pure order mass:", sum(Fraction(1,r[2]) for r in rows))
```
