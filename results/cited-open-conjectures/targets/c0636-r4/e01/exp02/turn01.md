```python
from itertools import chain, count

def admissible(J, n):
    d = 25 * n
    return J * (J - 1)**d >= 4 * J**d

def target(J, m, a, b):
    # z E'(z)/E(z) = -(J-1) + sum_d d z^d/(1-z^d).
    ds = (*range(2, m + 1), a, b)
    scale = 10**9
    while True:
        lo = -(J - 1) * scale
        for d in ds:
            u = (J - 1)**d
            lo += (scale * d * u) // (J**d - u)
        # The exact scaled sum lies in [lo, lo + len(ds)).
        t = lo // scale
        if (lo + len(ds) - 1) // scale == t:
            return t, (lo, lo + len(ds), scale)
        scale *= scale

def test(J):
    n = 61
    assert admissible(J, n)
    while admissible(J, n + 1):
        n += 1
    m = 5 * n
    a, b = 2*m - 1, 3*m - 1
    t, floor_certificate = target(J, m, a, b)
    assert 15*m + 5 < t <= (5*m*m - 5*m + 4)//2

    c = [1, -2, 1] + [0] * (t - 2)
    for d in chain(range(1, m + 1), (a, b)):
        for k in range(d, t + 1):
            c[k] += c[k - d]

    unsigned = c.copy()
    for d in range(5*m + 1, 6*m + 1):
        for k in range(t, d - 1, -1):
            c[k] -= c[k - d]
            unsigned[k] += unsigned[k - d]

    p, u = c[t], unsigned[t]
    assert u > 0 and (u - p) % 2 == 0
    print(f"J={J} n={n} m={m} t={t}", flush=True)
    print("tilt-index bounds (lo, exclusive_hi, denominator):", floor_certificate)
    print("exact coefficient:", p)
    print("exact even-plus-odd coefficient:", u)
    print("floor(10^9 * signed/unsigned) at t:", 10**9 * p // u, flush=True)
    return p

first = next(J for J in count(5) if admissible(J, 61))
for J in (first, 400, 500):
    if test(J) < 0:
        break
```
