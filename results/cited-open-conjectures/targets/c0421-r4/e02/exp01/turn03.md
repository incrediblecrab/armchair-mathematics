```python
from math import isqrt
import numpy as np
from sympy import isprime

# Count full-cutoff survivors, not just one witness, for three tight shells:
# the minimum S_R/m in each larger band and the minimum h/k in the first.
for p, c, expected_prefix, expected_W in [
    (27737, 3, 13741, 20569),
    (50441, 14, 25067, 15445),
    (97459, 2, 48487, 39564),
]:
    assert isprime(p)
    m = (p - 1) // 2
    k = 1 + isqrt(m - 1)
    h, R = k*k - m, 2*k
    M = sum(pow(4*j - 1, m, p) == 1 for j in range(1, k + 1))
    assert h == M
    square = np.zeros(p, dtype=bool)
    t = np.arange(m + 1, dtype=np.int64)
    square[t*t % p] = True
    cs = np.flatnonzero(~square).astype(np.int64)
    idx = int(np.searchsorted(cs, c))
    assert len(cs) == m and cs[idx] == c and pow(c, m, p) == p - 1
    assert (p - 1)**3 + (p - 1)**2 < 2**63

    a, b = np.ones_like(cs), np.ones_like(cs)
    tmp = np.empty_like(cs)
    hit = np.empty(m, dtype=bool)
    alive = np.ones(m, dtype=bool)
    I, W = 0, 1
    checkpoints = {R, m//4, m//2, 3*m//4, m-1, m}
    print("p k h=M R m c:", p, k, h, R, m, c)
    print("cutoff  incidences  distinct_hits  repeated_hits  survivors")
    for r in range(2, m + 1):
        inv = pow(r, -1, p)
        u, v = (2*r - 1)*inv % p, (1 - r)*inv % p
        np.multiply(b, u, out=tmp)
        if r % 2 == 0:
            tmp *= cs
        a *= v
        a += tmp
        a %= p
        a, b = b, a
        W = W*int(b[idx]) % p
        np.equal(b, 0, out=hit)
        I += int(np.count_nonzero(hit))
        alive[hit] = False
        if r in checkpoints:
            S = int(np.count_nonzero(alive))
            C = m - S
            print(r, I, C, I-C, S, flush=True)
            if r == R:
                assert S == expected_prefix
    assert alive[idx] and int(cs[alive][0]) == c and W == expected_W
    print("all-rank product at c:", W, flush=True)
```
