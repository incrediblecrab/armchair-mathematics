```python
from operator import mul
from mpmath import iv
import numpy as np

iv.dps = 60

def certified_floor(x):
    lo, hi = int(x.a), int(x.b)
    assert lo == hi and lo >= 0
    return lo

def parameters(h):
    H = iv.mpf(h)
    L = iv.log(H)
    n = certified_floor(H * (L - iv.log(L)) / 25)
    k = certified_floor(iv.pi**2 * H**2 / 6)
    return n, k

def log_derivative(m, t):
    v = [-2] * (t + 1)
    for ds, sign in ((range(1, m + 1), 1),
                     (range(5*m + 1, 6*m + 1), -1),
                     ((2*m - 1, 3*m - 1), 1)):
        for d in ds:
            for s in range(d, t + 1, d):
                v[s] += sign * d
    return v

def divide_binomial(x, d):
    # Within each residue class mod d, division is a prefix sum.
    stop = len(x) // d * d
    if not stop:
        return
    rows = x[:stop].reshape(-1, d)
    np.add.accumulate(rows, axis=0, out=rows)
    rem = len(x) - stop
    if rem:
        x[stop:] += x[stop-d:stop-d+rem]

def product_prefix(m, t):
    x = np.zeros(t + 1, dtype=object)
    x[0] = 1
    for j in range(1, m + 1):
        # The j-th partial product is [5m+j choose j]_q of degree 5mj.
        y = x[:min(t, 5*m*j) + 1]
        divide_binomial(y, j)
        d = 5*m + j
        if d < len(y):
            y[d:] -= y[:-d]
    for _ in range(2):
        x[1:] -= x[:-1]
    for d in (2*m - 1, 3*m - 1):
        divide_binomial(x, d)
    return x

for h in (100, 128, 200, 300, 370, 400):
    n, k = parameters(h)
    m = 5*n
    D = 5*m*m - 5*m + 4
    assert 2 <= k <= D - 2
    t = min(k, D-k)  # reciprocity
    v = log_derivative(m, t)
    x = product_prefix(m, t)
    if t <= 2000:
        p = [1]
        for j in range(1, t + 1):
            z, r = divmod(sum(map(mul, v[1:j+1], reversed(p))), j)
            assert r == 0
            p.append(z)
        assert p == x.tolist()
    # Use the exact product for the prefix and independently recover the
    # target coefficient from the stipulated logarithmic derivative.
    z, r = divmod(sum(map(mul, v[1:], x[-2::-1])), t)
    assert r == 0 and z == x[t]
    print(f"h={h} n={n} k={k} recurrence_index={t} p_k={z}", flush=True)
```
