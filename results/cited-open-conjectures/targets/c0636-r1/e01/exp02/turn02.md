```python
from operator import mul
from mpmath import iv
import numpy as np

iv.dps = 60

def floor_cert(x):
    lo, hi = int(x.a), int(x.b)
    assert lo == hi and lo >= 0
    return lo

def divide(x, d):
    stop = len(x) // d * d
    if stop == 0:
        return
    rows = x[:stop].reshape(-1, d)
    np.add.accumulate(rows, axis=0, out=rows)
    rem = len(x) - stop
    if rem:
        x[stop:] += x[stop-d:stop-d+rem]

def experiment(h):
    H = iv.mpf(h)
    logh = iv.log(H)
    n = floor_cert(H * (logh - iv.log(logh)) / 25)
    k = floor_cert(iv.pi**2 * H**2 / 6)
    m = 5*n
    a, b = 2*m-1, 3*m-1
    assert 2 <= k <= (5*m*m-5*m+4)//2

    # x starts as the unboxed prefactor, cancelling one factor of 1-q.
    x = np.zeros(k+1, dtype=object)
    x[0], x[1] = 1, -1
    for d in (*range(2, m+1), a, b):
        divide(x, d)

    # The unsigned contribution of all r-element numerator subsets is
    # q^L times x_initial * [m choose r]_q, L=5mr+r(r+1)/2.
    p = x.copy()
    even, odd = x[k], 0
    assert even >= 0
    L = 0
    for r in range(1, m+1):
        L += 5*m+r
        if L > k:
            break
        x = x[:k-L+1]
        d = m-r+1
        if d < len(x):
            x[d:] -= x[:-d]
        divide(x, r)
        term = x[-1]
        assert term >= 0
        if r % 2:
            odd += term
            p[L:] -= x
        else:
            even += term
            p[L:] += x

    v = np.full(k+1, -2, dtype=np.int64)
    assert sum(range(1, m+1)) + sum(range(5*m+1, 6*m+1)) + a+b+2 < 2**63
    for d in (*range(1, m+1), a, b):
        v[d::d] += d
    for d in range(5*m+1, 6*m+1):
        v[d::d] -= d
    z, rem = divmod(sum(map(mul, v[1:].tolist(), p[-2::-1])), k)
    assert rem == 0 and z == p[k] == even-odd
    print(f"h={h} n={n} k={k} p_k={z}", flush=True)
    if z:
        print("floor((even+odd)/abs(p_k)) =", (even+odd)//abs(z), flush=True)

for h in (370, 512, 640):
    experiment(h)
```
