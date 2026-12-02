```python
from functools import reduce
from math import comb, gcd, lcm
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

cases = [
    (4, (3, 5, 9), 4), (4, (3, 5, 10), 4),
    (4, (7, 11, 13, 14), 2), (4, (3, 5, 9, 14, 15), 4),
    (5, (3, 5, 24), 4), (5, (7, 11, 21), 2),
    (5, (3, 5, 9, 18), 4), (5, (3, 5, 10, 20), 4),
    (5, (7, 11, 21, 25), 2),
]

def facets(Z):
    # Rows of Z are codewords in HNF coordinates, indexed by binary message.
    n, d = Z.shape
    I = list(Z.T.rref()[1])
    J = I + [i for i in range(n) if i not in I]
    inv = Z[I, :].inv()
    W = Z[J, :] * inv
    rays = []
    for i in range(d):
        col = W[:, i]
        den = lcm(*(int(c.q) for c in col))
        h = tuple(int(c * den) for c in col)
        g = reduce(gcd, h)
        rays.append((tuple(c // g for c in h), ((1 << d) - 1) ^ (1 << i)))

    # Double description of the origin normal cone, in slack coordinates.
    for j in range(d, n):
        pos = [(h, z) for h, z in rays if h[j] > 0]
        neg = [(h, z) for h, z in rays if h[j] < 0]
        keep = [(h, z | ((1 << j) if h[j] == 0 else 0))
                for h, z in rays if h[j] >= 0]
        if pos and neg:
            incidence = [sum(1 << i for i, (_, z) in enumerate(rays) if z & (1 << t))
                         for t in range(j)]
            for a, za in pos:
                for b, zb in neg:
                    z = za & zb
                    if z.bit_count() < d - 2:
                        continue
                    face, t = (1 << len(rays)) - 1, z
                    while t and face.bit_count() > 2:
                        bit = t & -t
                        face &= incidence[bit.bit_length() - 1]
                        t -= bit
                    if face.bit_count() == 2:
                        h = tuple(a[j] * y - b[j] * x for x, y in zip(a, b))
                        g = reduce(gcd, h)
                        keep.append((tuple(c // g for c in h), z | (1 << j)))
        rays = keep

    slacks = set()
    for h, _ in rays:
        v = [0] * n
        for i, c in zip(J, h):
            v[i] = c
        assert min(v) == v[0] == 0 and reduce(gcd, v) == 1
        for y in range(n):
            slacks.add(tuple(v[x ^ y] for x in range(n)))
    T = sp.Matrix(sorted(slacks))
    b = T[:, 0]
    A = (T[:, I] - b * sp.ones(1, d)) * inv.T
    assert A * Z.T + b * sp.ones(1, n) == T
    assert all(c.q == 1 for c in A)
    assert all(reduce(gcd, map(int, row)) == 1 for row in A.tolist())
    return A, b  # A*z + b >= 0

def counts(H, A, b, last):
    d = H.rows
    R = H.inv().T
    den = lcm(*(int(c.q) for c in R))
    D = np.array(R * den, dtype=np.int64)
    U = np.array(A.T, dtype=np.int64)
    B = np.array(b.T, dtype=np.int64)
    # Bound every integer matrix-product intermediate before using int64.
    bound = last * d * max(1, int(abs(D).max()))
    assert max(bound, bound * d * int(abs(U).max()) + last * int(abs(B).max())) < 2**62
    out = []
    for k in range(last + 1):
        base = k + 1
        powers = base ** np.arange(d, dtype=np.int64)
        total = 0
        for start in range(0, base**d, 8192):
            ids = np.arange(start, min(start + 8192, base**d), dtype=np.int64)
            X = (ids[:, None] // powers) % base
            Y = X @ D
            Z = Y[(Y % den == 0).all(axis=1)] // den
            total += int(((Z @ U + k * B) >= 0).all(axis=1).sum())
        out.append(total)
    return out

for q, E, r in cases:
    S = tuple(1 << i for i in range(q)) + E
    d = len(S)
    V = sp.Matrix([[(a & x).bit_count() % 2 for a in S] for x in range(1 << q)])
    H = hermite_normal_form(V.T)
    Z = V * H.inv().T
    assert all(c.q == 1 for c in Z)
    A, b = facets(Z)
    m = H.inv() * (sp.ones(d, 1) * sp.Rational(r, 2))
    assert all(c.q == 1 for c in m)
    assert A * m + r * b == sp.ones(A.rows, 1)
    s = d + 1 - r
    L = counts(H, A, b, s // 2)
    assert L[:2] == [1, 1 << q]
    low = [sum((-1)**i * comb(d + 1, i) * L[j-i] for i in range(j+1))
           for j in range(len(L))]
    h = [low[min(i, s-i)] for i in range(s+1)]
    gamma = []
    for i, v in enumerate(low):
        gamma.append(v - sum(g * comb(s - 2*j, i-j) for j, g in enumerate(gamma)))
    print("q, extras, r, #facets, L(0..floor(s/2)), h*, gamma:",
          q, E, r, A.rows, L, h, gamma, flush=True)
```
