```python
from collections import Counter
from itertools import combinations, product
import numpy as np
from sympy import GF
from sympy.polys.rings import ring

def directions(A, p):
    D = set()
    for a, b in combinations(A, 2):
        v = tuple((y - x) % p for x, y in zip(a, b))
        k = pow(next(t for t in v if t), -1, p)
        D.add(tuple(k * t % p for t in v))
    return sorted(D)

def rank_mod(rows, p):
    B = np.asarray(rows, dtype=np.int64) % p
    k = 0
    for j in range(B.shape[1]):
        hits = np.flatnonzero(B[k:, j])
        if not hits.size:
            continue
        i = k + int(hits[0])
        B[[k, i]] = B[[i, k]]
        pivot = B[k, j:] * pow(int(B[k, j]), -1, p) % p
        B[k+1:, j:] = (B[k+1:, j:] - B[k+1:, j:j+1] * pivot) % p
        k += 1
    return k

def tangent_nullity(D, pg, e, p):
    # e < p+1: a binary degree-e form vanishing on a whole rational
    # projective line is identically zero. These are divisibility tests.
    assert e < p + 1
    exps = [(i, j, e-i-j) for i in range(e+1) for j in range(e-i+1)]
    E = np.array([[pow(x, i, p)*pow(y, j, p)*pow(z, k, p) % p
                   for i, j, k in exps] for x, y, z in pg], dtype=np.int64)
    P = np.array(pg, dtype=np.int64)
    blocks = []
    for v in D:
        on_line = E[(P @ v) % p == 0]
        blocks.append(np.hstack([c * on_line for c in v]))
    return 3 * len(exps) - rank_mod(np.vstack(blocks), p)

# Test the obstruction immediately above its proposed cutoff. The axes
# guarantee nonplanarity, and all directions are computed from actual pairs.
for p in (7, 13, 19, 31):
    m = (p-1)//3
    H = [h for h in range(1, p) if pow(h, m, p) == 1]
    A = [(0, 0, 0)] + [tuple(h if i == j else 0 for i in range(3))
                        for j in range(3) for h in H]
    assert len(set(A)) == p
    D = directions(A, p)
    R, x, y, z = ring("x,y,z", GF(p))
    X = (x, y, z)
    def linear(a):
        return sum((c*t for c, t in zip(a, X)), R.zero)
    nodes = [linear(a) for a in A]
    for r in range(1, p-1):
        M = sum((l**r for l in nodes), R.zero)
        if M:
            break
    assert r == m and M == m*(x**m + y**m + z**m)
    G = R.one
    for v in D:
        G *= linear(v)
    assert G == x*y*z*(x**m-y**m)*(x**m-z**m)*(y**m-z**m)

    pg = [(1,i,j) for i,j in product(range(p), repeat=2)]
    pg += [(0,1,j) for j in range(p)] + [(0,0,1)]
    permutations = 0
    for u in pg:
        vals = [sum(a*b for a,b in zip(u,t)) % p for t in A]
        off_secants = all(sum(a*b for a,b in zip(u,v)) % p for v in D)
        assert off_secants == (len(set(vals)) == p)
        if off_secants:
            permutations += 1
            assert sum(pow(t,r,p) for t in vals) % p == 0

    U = [t**(m+1) for t in X]
    minors = (y**p*z-z**p*y, z**p*x-x**p*z, x**p*y-y**p*x)
    det = sum((a*b for a,b in zip(minors,U)), R.zero)
    e = r + len(D) - p - 1
    assert e == r+1 and M*G == -m*det and det
    for v in D:
        assert not (sum((a*b for a,b in zip(v,U)), R.zero) % linear(v))

    dims = [tangent_nullity(D, pg, d, p) for d in (r, r+1)]
    radial_dims = [d*(d+1)//2 for d in (r, r+1)]
    print(f"p={p} |A|={len(A)} D={len(D)} r={r} e={e} "
          f"permutation_projections={permutations} "
          f"tangent_nullities={dims} radial_dimensions={radial_dims} "
          f"M_r*G=-{m}*det verified")

# Independent exhaustive check at p=5. Every nonplanar five-set can
# be normalized to this frame, leaving just the fifth point to choose.
p = 5
frame = [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
hist = Counter(len(directions(frame+[a], p))
               for a in product(range(p), repeat=3) if a not in frame)
print("p=5 exhaustive normalized direction histogram:", sorted(hist.items()))
```
