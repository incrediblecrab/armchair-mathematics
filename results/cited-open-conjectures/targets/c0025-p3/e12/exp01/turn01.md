```python
from collections import Counter, deque
from fractions import Fraction
from functools import cache
from math import prod
import numpy as np
import sympy as sp

# Bourbaki numbering, in coordinates y_i = <alpha_i,x>.
I = np.eye(8, dtype=np.int64)
C = 2 * I
for i, j in [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7), (7, 8)]:
    C[i-1, j-1] = C[j-1, i-1] = -1
h = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
z = np.zeros(8, dtype=np.int64)
normals = np.vstack((-h, I))
gram = normals @ C @ normals.T
refl = [(I - np.outer(C @ h, h), C @ h)]
refl += [(I - np.outer(C[:, i], I[i]), z) for i in range(8)]
assert sum(h) + 1 == 30

# Enumerate affine Weyl alcoves gA in 2A. Their interior points
# g(1,...,1)/30 (with translation applied after division) distinguish them.
queue = deque([(I, z)])
seen = {tuple(np.ones(8, dtype=np.int64))}
alcoves = []
while queue:
    W, b = queue.popleft()
    alcoves.append((W, b))
    for R, a in refl:
        U, v = W @ R, W @ a + b
        p = U.sum(axis=1) + 30*v
        k = tuple(p)
        if k not in seen and min(p) > 0 and h @ p < 60:
            seen.add(k)
            queue.append((U, v))
assert len(alcoves) == 256

@cache
def positive_root_count(nodes):
    n = len(nodes)
    nbr = [[j for j in range(n) if gram[nodes[i], nodes[j]] == -1]
           for i in range(n)]
    roots = {tuple(int(i == j) for j in range(n)) for i in range(n)}
    todo = list(roots)
    while todo:
        t = todo.pop()
        for i in range(n):
            if 2*t[i] - sum(t[j] for j in nbr[i]) == -1:
                u = t[:i] + (t[i]+1,) + t[i+1:]
                if u not in roots:
                    roots.add(u)
                    todo.append(u)
    return len(roots)

@cache
def flag_count(orbits):
    # For F-stable J, sum_K (-1)^|K/F| P_J/P_K = 2^N_J:
    # inclusion-exclusion on descents leaves only the longest element.
    if not orbits:
        return 1
    r = len(orbits)
    acc = Fraction(0)
    for mask in range((1 << r) - 1):
        K = tuple(orbits[i] for i in range(r) if mask >> i & 1)
        acc += Fraction((-1)**len(K), flag_count(K))
    nodes = tuple(sorted(j for o in orbits for j in o))
    P = (2**positive_root_count(nodes) - (-1)**r) / acc
    assert P.denominator == 1 and P.numerator % 2 == 1
    return P.numerator

rows = {}
for W, b in alcoves:
    M = sp.Matrix((2*I - W).tolist())
    d = abs(int(M.det(method="domain-ge")))
    x = tuple(M.inv() * sp.Matrix(b.tolist()))
    height = sum(int(a)*v for a, v in zip(h, x))
    assert min(x) >= 0 and height <= 1 and d % 2 == 1
    assert x not in rows
    J = tuple(([0] if height == 1 else []) +
              [i+1 for i, t in enumerate(x) if t == 0])
    idx = {tuple(normals[j]): j for j in J}
    perm = {j: idx[tuple(W.T @ normals[j])] for j in J}
    assert set(perm.values()) == set(J)
    unseen, orbits = set(J), []
    while unseen:
        j = min(unseen)
        o = []
        while j in unseen:
            unseen.remove(j)
            o.append(j)
            j = perm[j]
        assert j == o[0]
        orbits.append(tuple(sorted(o)))
    N = positive_root_count(J)
    # An F-stable Borel of the connected centralizer has torus
    # order d and unipotent radical order 2^N.
    c = d * (2**N) * flag_count(tuple(orbits))
    c2 = c & -c
    assert c2 == 2**N
    rows[x] = (Fraction(c2*c2, c), c)

order = 2**120 * prod(2**j - 1 for j in (2, 8, 12, 14, 18, 20, 24, 30))
assert rows[(0,)*8][1] == order
assert all(order % c == 0 for _, c in rows.values())
ranked = sorted(rows.values())
total = sum(w for w, c in ranked)
assert len(ranked) == 256 and total == 1
low = ranked[:128]
bound = sum(w for w, c in low)
target = Fraction(89, 325)
print("class count, total mass:", len(ranked), total)
print("smallest 128 mass:", bound)
print("excess over 89/325:", bound-target)
print("masses at ranks 1, 128, 129, 256:", [ranked[i][0] for i in (0,127,128,255)])
print("lower-half certificate (centralizer order, multiplicity):",
      sorted(Counter(c for _, c in low).items()))
print("need separate Levi fusions:", bound < target)
```
