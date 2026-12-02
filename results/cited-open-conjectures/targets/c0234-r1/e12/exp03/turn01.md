```python
from itertools import permutations, islice, product
from math import prod
import numpy as np
import sympy as sp

p = 11
inv = np.array([0] + [pow(i, -1, p) for i in range(1, p)], dtype=np.int16)
params = np.array(list(product(range(p), repeat=2)), dtype=np.int16)
sites = np.arange(8)
tails = permutations(range(2, 11), 6)
tested = nonzero = balanced = 0
passes = [0] * 8
first = None

while block := list(islice(tails, 384)):
    x = np.array([(0, 1) + t for t in block], dtype=np.int16)[:, None, :]
    prev, nxt = np.roll(x, 1, axis=2), np.roll(x, -1, axis=2)
    t = (params[None, :, 0, None] * x + params[None, :, 1, None]) % p

    # Solve for a*(x-prev) and b*(x-nxt), whose sum is 1.
    a = (t - x - nxt) * inv[((x-prev)*(prev-nxt)) % p] % p
    b = (x + prev - t) * inv[((x-nxt)*(prev-nxt)) % p] % p
    assert np.all((a*(x-prev) + b*(x-nxt)) % p == 1)
    assert np.all((a*(x*x-prev*prev) + b*(x*x-nxt*nxt)) % p == t)

    good = ((a != 0) & (b != 0)).all(axis=2)
    tested += good.size
    nonzero += int(good.sum())
    pa = np.prod(a, axis=2, dtype=np.int64)
    pb = np.prod(b, axis=2, dtype=np.int64)
    rows, cols = np.nonzero(good & ((pa + pb) % p == 0))
    balanced += len(rows)

    aa, bb = a[rows, cols], b[rows, cols]
    L = np.zeros((len(rows), 8, 8), dtype=np.int16)
    L[:, sites, sites] = (aa + bb) % p
    L[:, sites, (sites-1) % 8] = -aa % p
    L[:, sites, (sites+1) % 8] = -bb % p

    # When all earlier coefficients vanish, Newton's identity gives
    # [y^(8-j)] det(yI-L) = -tr(L^j)/j; j=1,...,8 is invertible.
    power = L
    for j in range(1, 9):
        ok = (np.trace(power, axis1=1, axis2=2) % p == 0)
        passes[j-1] += int(ok.sum())
        rows, cols = rows[ok], cols[ok]
        if not len(rows):
            break
        if j != 8:
            L = L[ok]
            power = (power[ok] @ L) % p

    if len(rows) and first is None:
        r, c = int(rows[0]), int(cols[0])
        first = tuple(map(int, x[r, 0])), tuple(map(int, params[c])), \
                tuple(map(int, a[r, c])), tuple(map(int, b[r, c]))

assert tested == 7_318_080
print("tested, nonzero, balanced:", tested, nonzero, balanced)
print("successive characteristic-coefficient passes:", passes)
print("first (x,(A,B),a,b):", first)

if first is not None:
    x, AB, a, b = first
    M = sp.zeros(8)
    for i in range(8):
        M[i,i] = a[i] + b[i]
        M[i,(i-1)%8] = -a[i]
        M[i,(i+1)%8] = -b[i]
    print("characteristic coefficients mod 11:",
          [int(v) % p for v in M.charpoly().all_coeffs()])
    print("products mod 11:", prod(a) % p, prod(b) % p)
    e = tuple(v for pair in zip(a,b) for v in pair)
    h = [1]
    for v in e[:-1]:
        h.append(pow(v*h[-1], -1, p))
    assert e[-1]*h[-1]*h[0] % p == p-1
    print("half-increments:", h)

    l, r = [0]*29, [0]*29
    vertices, residuals = [], []
    for step, inc in enumerate(h + [-v for v in h]):
        side = step % 2
        moving, fixed = (l,r) if side == 0 else (r,l)
        moving[0] = (moving[0] + inc) % p
        for i in range(2, 29):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            moving[i] = (rhs - fixed[i]) % p
            if side == 0 and i == 2:
                l[1] = l[2]
        assert l[1] == l[2] and r[1] == 0
        vertices.append((side, tuple(moving)))
        for i in range(2, 29):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            residuals.append((l[i]+r[i]-rhs) % p)
    print("zero-edge return, distinct vertices, cyclic backtracks, zero residuals:",
          not any(l+r), len(set(vertices)),
          sum(v == vertices[i-2] for i,v in enumerate(vertices)),
          (residuals.count(0), len(residuals)))
```
