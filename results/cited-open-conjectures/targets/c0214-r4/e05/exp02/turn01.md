```python
from fractions import Fraction
from math import comb, factorial
import numpy as np

def slices(w, q):
    rows = [[] for _ in range(w + 1)]
    for i, a in enumerate(range(w, 0, -2), 1):
        for offset in range(max(0, a - q), a):
            rows[w - offset].append(i)
    return rows

def band_values(q):
    R = slices(41, q)
    sizes = {}
    values = {}
    for w in range(13, 42):
        r = slices(w, q)
        assert r == R[:w + 1]
        sizes[w] = sum(map(len, r))
        values[w] = [0]

    for t in range(1, sizes[41] + 2):
        coords = {1: (np.arange(t),), 2: np.triu_indices(t)}
        v = np.ones(t, dtype=object)
        for h in range(2, 42):
            old, new = R[h - 1], R[h]
            x = dict(zip(new, coords[len(new)]))
            # An old cell in row i is east of new[i] and north of new[i+1],
            # whenever those cells exist. Upper indices here are exclusive.
            bounds = [(x.get(i, 0), x.get(i + 1, t - 1) + 1) for i in old]
            if len(old) == 1:
                S = np.empty(t + 1, dtype=object)
                S[0], S[1:] = 0, v.cumsum()
                a, b = bounds[0]
                v = S[b] - S[a]
            else:
                S = np.zeros((t + 1, t + 1), dtype=object)
                u, z = coords[2]
                S[u + 1, z + 1] = v
                S = S.cumsum(axis=0).cumsum(axis=1)
                (a, b), (c, d) = bounds
                v = S[b, d] - S[a, d] - S[b, c] + S[a, c]
            if h in sizes and t <= sizes[h] + 1:
                values[h].append(int(v.sum()))
    return values

def ordinary_control(w, t):
    parts = list(range(w, 0, -2))
    rho = [i + a for i, a in enumerate(parts)]
    sigma = [i + max(0, a - 3) for i, a in enumerate(parts)]
    assert all(a >= b for a, b in zip(sigma, sigma[1:]))
    A = []
    for i, r in enumerate(rho):
        row = []
        for j, s in enumerate(sigma):
            dx, dy = r - s - i + j, t - 1 + i - j
            row.append(comb(dx + dy, dx) if min(dx, dy) >= 0 else 0)
        A.append(row)
    den = 1
    for k in range(len(A) - 1):
        pivot = A[k][k]
        assert pivot != 0
        for i in range(k + 1, len(A)):
            b = A[i][k]
            for j in range(k + 1, len(A)):
                A[i][j] = (pivot * A[i][j] - b * A[k][j]) // den
        den = pivot
    return A[-1][-1]

def coefficients(values):
    n = len(values) - 2
    c, d = [], values
    while d:
        c.append(d[0])
        d = [y - x for x, y in zip(d, d[1:])]
    assert c.pop() == 0 and c[0] == 0 and c[1] == 1 and c[n] > 0
    den = factorial(n)
    A, falling = [0] * (n + 1), [1]
    for k, ck in enumerate(c):
        scale = ck * (den // factorial(k))
        for j, s in enumerate(falling):
            A[j] += scale * s
        falling = [u - k * v for u, v in zip([0] + falling, falling + [0])]
    linear = sum(Fraction((-1)**(k-1) * c[k], k) for k in range(1, n + 1))
    assert A[0] == 0 and sum(A) == den and Fraction(A[1], den) == linear
    return c, A, den, linear

first_negative = None
for q in (3, 4):
    V = band_values(q)
    records = {0: [], 1: []}
    signs = [0, 0, 0]  # negative, zero, positive, excluding the constant
    controls = 0
    for w, vals in V.items():
        if q == 3 and w % 2 == 0:
            for t, v in enumerate(vals[1:], 1):
                assert ordinary_control(w, t) == v, (q, w, t)
                controls += 1
        c, A, den, linear = coefficients(vals)
        records[w % 2].append((w, linear))
        for j, a in enumerate(A[1:], 1):
            signs[1 + (a > 0) - (a < 0)] += 1
            if a < 0 and first_negative is None:
                first_negative = (w, q, j, str(Fraction(a, den)), c[1:])
    print("q", q, "nonconstant signs (-,0,+)", signs, "determinant evaluations", controls)
    for parity, seq in records.items():
        minimum = min(v for w, v in seq)
        changes = [b - a for (_, a), (_, b) in zip(seq, seq[1:])]
        print("parity", parity, "widths", len(seq), "minimum", str(minimum),
              "at", [w for w, v in seq if v == minimum],
              "first", str(seq[0][1]), "last", str(seq[-1][1]),
              "steps (down,flat,up)", tuple(sum((v > 0) - (v < 0) == s for v in changes)
                                             for s in (-1, 0, 1)))
print("first negative (w,q,degree,coefficient,chain vector):", first_negative)
```
