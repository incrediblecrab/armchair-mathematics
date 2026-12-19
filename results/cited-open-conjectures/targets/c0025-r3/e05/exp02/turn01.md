```python
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
import numpy as np

E = np.eye(8, dtype=np.int16)
T = np.zeros((8, 8, 8), dtype=np.int16)
T[0, :] = T[:, 0] = E
for i in range(1, 8):
    T[i, i] = -E[0]
for i, j, k in [(1,2,3), (1,4,5), (1,7,6), (2,4,6),
                (2,5,7), (3,4,7), (3,6,5)]:
    for a, b, c in [(i,j,k), (j,k,i), (k,i,j)]:
        T[a,b], T[b,a] = E[c], -E[c]

def mul(x, y):
    return np.einsum("i,j,ijk->k", x, y, T) % 3

# This octonion algebra is split: its norm is sum(x_i^2),
# and e1+e2+e3 is nonzero and isotropic.
V = np.array(list(product(range(3), repeat=7)), dtype=np.int16)
norm = (V * V).sum(axis=1) % 3
unit = np.pad(V[norm == 1], ((0,0), (1,0)))
rng = Random(224)
def pick(pool):
    return pool[rng.randrange(len(pool))]

# Randomness selects generators only. Multiplicativity and the full
# generated order are checked; no fixed-point count is sampled.
generators = []
for _ in range(5):
    u = pick(unit)
    v = pick(unit[(unit @ u) % 3 == 0])
    uv = mul(u, v)
    w = pick(unit[np.all((unit @ np.column_stack((u, v, uv))) % 3 == 0, axis=1)])
    C = np.column_stack((E[0], u, v, uv, w, mul(u,w), mul(v,w), mul(uv,w)))
    assert np.array_equal(C.T @ C % 3, E)
    for i, j in product(range(8), repeat=2):
        assert np.array_equal(mul(C[:,i], C[:,j]), C @ T[i,j] % 3)
    generators.append(C[1:,1:].copy())
    print("Cayley triple (images of e1,e2,e4):",
          " ".join("".join(map(str, x[1:])) for x in (u,v,w)))

canonical = V[np.arange(len(V)), np.argmax(V != 0, axis=1)] == 1
powers = 3 ** np.arange(7)
I = np.eye(7, dtype=np.int16)
order = 3**6 * (3**6 - 1) * (3**2 - 1)

for a, expected_n in [(1, 351), (2, 378)]:
    L = V[canonical & (norm == a)]
    minus_L = (-L) % 3
    n = len(L)
    assert n == expected_n
    index = np.full(3**7, -1, dtype=int)
    index[L @ powers] = index[minus_L @ powers] = np.arange(n)
    perms = [index[((L @ s.T) % 3) @ powers] for s in generators]
    assert all(np.array_equal(np.sort(p), np.arange(n)) for p in perms)

    # R[j] sends base line 0 to j. Its inverse is its transpose.
    R = [None] * n
    R[0] = I
    orbit = [0]
    for j in orbit:
        for s, p in zip(generators, perms):
            k = p[j]
            if R[k] is None:
                R[k] = (s @ R[j]) % 3
                orbit.append(k)
    assert len(orbit) == n

    H, seen, hgens = [I], {I.tobytes()}, []
    for j in orbit:
        for s, p in zip(generators, perms):
            h = (R[p[j]].T @ s @ R[j]) % 3
            if h.tobytes() in seen:
                continue
            hgens.append(h)
            H, seen = [I], {I.tobytes()}
            for b in H:
                for t in hgens:
                    c = (t @ b) % 3
                    key = c.tobytes()
                    if key not in seen:
                        seen.add(key)
                        H.append(c)
    assert n * len(H) == order

    hist = Counter()
    for h in H:
        image = (L @ h.T) % 3
        fixed = (image == L).all(axis=1) | (image == minus_L).all(axis=1)
        assert fixed[0]
        hist[int(fixed.sum())] += 1

    # For f>0, the n*c incidences coming from a stabilizer bin of
    # size c count each ambient element with f fixed lines f times.
    assert hist[n] == 1 and all(n*c % f == 0 for f,c in hist.items())
    derangements = order - sum(n*c // f for f,c in hist.items())
    delta = 1 - sum(Fraction(c, f) for f,c in hist.items()) / len(H)
    assert delta == Fraction(derangements, order)
    print("norm:", a, "orbit:", n, "|H|:", len(H), "|G|:", order)
    print("fixed lines -> stabilizer elements:", dict(sorted(hist.items())))
    print("derangements:", derangements, "delta:", delta,
          "delta - 89/325:", delta - Fraction(89, 325))
```
