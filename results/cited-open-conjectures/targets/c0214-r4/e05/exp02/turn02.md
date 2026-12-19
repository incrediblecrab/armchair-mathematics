```python
from fractions import Fraction
from functools import cache
from math import comb
import numpy as np

def parts(w):
    return list(range(w, 0, -2))

def size(w, q):
    return sum(min(a, q) for a in parts(w))

@cache
def paths(dx, dy):
    return comb(dx + dy, dx) if dx >= 0 and dy >= 0 else 0

def determinant_count(w, q, t):
    a = parts(w)
    r = len(a)
    starts = [(max(0, length - q) - 1, i) for i, length in enumerate(a, 1)]
    ends = [(length - 1, i + t - 1) for i, length in enumerate(a, 1)]

    def column(x, y):
        return [paths(X - x, Y - y) for X, Y in ends]

    # Eliminate the fixed first r-2 path columns once, keeping the linear
    # forms that send each possible last column to its two bordered minors.
    k0 = r - 2
    fixed = list(zip(*(column(x, y) for x, y in starts[:k0])))
    M = [list(row) + [int(i == j) for j in range(r)] for i, row in enumerate(fixed)]
    D = 1
    for k in range(k0):
        p = M[k][k]
        assert p > 0
        for i in range(k + 1, r):
            b = M[i][k]
            for j in range(k + 1, k0 + r):
                M[i][j] = (p * M[i][j] - b * M[k][j]) // D
        D = p
    forms = [row[k0:] for row in M[-2:]]

    def project(x, y):
        v = column(x, y)
        return tuple(sum(a*b for a, b in zip(f, v)) for f in forms)

    def wedge(u, v):
        return u[0]*v[1] - u[1]*v[0]

    if starts[-2][0] != starts[-1][0]:
        assert q == 3 and w % 2 == 0
        numerator = wedge(project(*starts[-2]), project(*starts[-1]))
    else:
        # b is the entry in (r-1,r-1). Row r must start at value >= b.
        # Both path sources have x=-1. Moving their heights to r-1+b
        # and r+b forces the penultimate path's first step to be east:
        # its north neighbor is the last source. Hence its first entry
        # is exactly b. Every other source lies strictly to the right.
        assert starts[-2:] == [(-1, r-1), (-1, r)]
        assert all(x > -1 for x, y in starts[:-2])
        tail = [project(-1, r-1+b) for b in range(t+1)]
        numerator = sum(wedge(u, v) for u, v in zip(tail, tail[1:]))
    count, rem = divmod(numerator, D)
    assert rem == 0 and count > 0
    return count

def slice_counts(q):
    R = [[] for _ in range(42)]
    for i, a in enumerate(parts(41), 1):
        for d in range(max(0, a-q), a):
            R[41-d].append(i)
    V = {w: [0] for w in range(13, 42)}
    for t in range(1, size(41, q)+1):
        coords = {1: (np.arange(t),), 2: np.triu_indices(t)}
        v = np.ones(t, dtype=object)
        for h in range(2, 42):
            old, new = R[h-1], R[h]
            x = dict(zip(new, coords[len(new)]))
            bounds = [(x.get(i, 0), x.get(i+1, t-1)+1) for i in old]
            if len(old) == 1:
                S = np.empty(t+1, dtype=object)
                S[0], S[1:] = 0, v.cumsum()
                a, b = bounds[0]
                v = S[b] - S[a]
            else:
                S = np.zeros((t+1, t+1), dtype=object)
                u, z = coords[2]
                S[u+1, z+1] = v
                S = S.cumsum(axis=0).cumsum(axis=1)
                (a, b), (c, d) = bounds
                v = S[b,d] - S[a,d] - S[b,c] + S[a,c]
            if h in V and t <= size(h, q):
                V[h].append(int(v.sum()))
    return V

for q in (3, 4):
    V = slice_counts(q)
    checks = {"ordinary": 0, "conditioned": 0}
    formula_matches = []
    for w, vals in V.items():
        n = size(w, q)
        assert len(vals) == n+1
        for t in range(1, n+1):
            det = determinant_count(w, q, t)
            assert det == vals[t], (w, q, t, det, vals[t])
            checks["ordinary" if q == 3 and w % 2 == 0 else "conditioned"] += 1
        # Derivative at zero of the Lagrange interpolation on 0,...,n.
        linear = sum(Fraction((-1)**(t-1) * comb(n, t) * vals[t], t)
                     for t in range(1, n+1))
        predicted = Fraction(1, ((w+1)//2) * comb(w, w//2))
        if linear == predicted:
            formula_matches.append(w)
        else:
            print("width formula mismatch:", q, w, linear, predicted)
    print("q =", q, "independent determinant matches:", checks,
          "width formula matches:", formula_matches, flush=True)
```
