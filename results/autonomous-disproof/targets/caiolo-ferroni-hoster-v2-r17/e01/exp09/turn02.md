```python
from math import comb, gcd
from itertools import accumulate
from fractions import Fraction

R = 64
L = 3

def gammas(R, m):
    W, T = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r-1)*m
        W = [v + a*w for v, w in zip([0]+W, W+[0])]
        diff = [0]*(r+1)
        for k in range(r-1):
            d = r-k
            for j, c in enumerate(T[k]):
                z = W[k]*c
                diff[j+1] += z
                diff[j+d] -= z
        T.append(list(accumulate(diff[:-1])))
        h = T[r].copy()
        for k in range(r):
            for j, c in enumerate(T[k]):
                h[j] += W[k]*c
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for j in range((r-1)//2+1):
            g.append(h[j] - sum(c*comb(r-1-2*i, j-i) for i, c in enumerate(g)))
        yield tuple(g)

orders = [1] + list(range(L, L+R+1))
data = {m: list(gammas(R, m)) for m in orders}

def primitive(a):
    c = gcd(*a)
    return tuple(v//c for v in a)

def newton_rows(r):
    # Gamma has m-degree <= r-1: the final Whitney step to corank
    # zero has degree at most its rank drop minus one.
    a = [data[L+j][r-1] for j in range(r+1)]
    rows = []
    for k in range(r):
        rows.append(primitive(a[0]))
        a = [tuple(y-x for x, y in zip(v, w)) for v, w in zip(a, a[1:])]
    assert not any(a[0])
    return rows

def dyadic_sign(f, p, b):
    # Evaluate at t = -p/2**b, after clearing the denominator.
    h = f[-1]
    shift = 0
    for c in reversed(f[:-1]):
        shift += b
        h = -p*h + (c << shift)
    return (h > 0) - (h < 0)

def separators(rows, r, bits=5):
    d = len(rows[0])-1
    assert all(f[0] > 0 and f[-1] > 0 for f in rows)
    # First/last Newton rows screen candidate points; all rows certify them.
    fs = [rows[0]] if len(rows) == 1 else [rows[0], rows[-1], *rows[1:-1]]
    points = []
    want = -1
    for e in range(-r-3, 3*r.bit_length()+6):
        for j in range(1 << bits, 2 << bits):
            p, b = (j << max(e-bits, 0)), max(bits-e, 0)
            if all(dyadic_sign(f, p, b) == want for f in fs):
                points.append(Fraction(p, 1 << b))
                if len(points) == d-1:
                    return points
                want = -want
    return None

uniform, braid, missed = [], [], []
for r in range(8, R+1):
    rows = newton_rows(r)
    pts = separators(rows, r)
    if pts is not None:
        uniform.append(r)
    else:
        missed.append(r)
    br = separators([primitive(data[1][r-1])], r)
    if br is not None:
        braid.append(r)
    if r in [8, 16, 32, 48, 64]:
        print("r", r, "degree", (r-1)//2, "uniform integer m>=3:", pts is not None,
              "braid:", br is not None, flush=True)
        if r in [8, 64] and pts is not None:
            print("positive magnitudes of interior uniform sign witnesses:",
                  ", ".join(map(str, pts)), flush=True)
print("uniform ranks certified:", uniform)
print("braid ranks certified:", braid)
print("no common mesh certificate (not counterexamples):", missed)
```
