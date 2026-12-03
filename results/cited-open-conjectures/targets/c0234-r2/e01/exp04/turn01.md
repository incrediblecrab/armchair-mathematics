```python
import numpy as np
from math import prod

# P(e)[j] counts weighted j-edge matchings on a path, modulo 5.
def path(e, m, size):
    prev = np.zeros((m + 1, size), dtype=np.uint8)
    prev[0] = 1
    cur = prev.copy()
    for i, a in enumerate(e, 1):
        nxt = cur.copy()
        d = min(m, (i + 1) // 2)
        nxt[1:d+1] = (cur[1:d+1] + a * prev[:d]) % 5
        prev, cur = cur, nxt
    return cur

def graph_certificate(c):
    n = len(c)
    k = 2*n - 4
    w = [1]
    for a in c[:-1]:
        w.append(pow(a*w[-1] % 5, -1, 5))
    t = pow(c[-1]*w[-1]*w[0] % 5, -1, 5)
    eps = w + [a * (t if i % 2 == 0 else pow(t, -1, 5)) % 5
               for i, a in enumerate(w)]
    assert all(eps)
    zero = (0,) * (k + 1)
    l, r = zero, zero
    left, right = set(), set()
    for u, v in zip(eps[::2], eps[1::2]):
        left.add(tuple(l))
        right.add(tuple(r))
        x = (l[0] + u) % 5
        l = [x, 0] + [0]*(k-1)
        for i in range(2, k+1):
            l[i] = ((r[0]*l[i-2] if i % 4 >= 2 else x*r[i-2]) - r[i]) % 5
            if i == 2:
                l[1] = l[2]
        y = (r[0] + v) % 5
        r = [y, 0] + [0]*(k-1)
        for i in range(2, k+1):
            r[i] = ((y*l[i-2] if i % 4 >= 2 else x*r[i-2]) - l[i]) % 5
    assert tuple(l) == tuple(r) == zero
    assert len(left) == len(right) == n
    return ''.join(map(str, eps))

for n in (7, 11, 13):
    m = (n-1)//2
    hits = [0]*m
    witness = None
    # Normalize c_n=1. Once c_1,...,c_{n-2} are fixed, mu_1=0
    # determines c_{n-1}; reject precisely when that value is zero.
    total = 4**(n-2)
    for start in range(0, total, 16384):
        ids = np.arange(start, min(start+16384, total), dtype=np.uint32)
        e = [((ids >> (2*i)) & 3).astype(np.uint8) + 1 for i in range(n-2)]
        a = ((4 - (np.sum(e, axis=0, dtype=np.int16) % 5)) % 5).astype(np.uint8)
        valid = a != 0
        e.append(a)
        P = path(e, m, len(ids))
        S = path(e[1:-1], m-1, len(ids))
        mu = (P[1:] + S) % 5  # split on whether edge n is used
        assert np.all(mu[0] == 0)
        for j in range(m):
            valid &= mu[j] == 0
            hits[j] += int(valid.sum())
        if witness is None and np.any(valid):
            h = int(np.flatnonzero(valid)[0])
            witness = [int(x[h]) for x in e] + [1]
    N = 4*hits[-1]
    E = N*5**m - 4**n
    assert N % (4*n) == 0
    print("n =", n, "normalized prefix-vanishing counts =", hits,
          "N =", N, "orbits =", N//(4*n), "E =", E)
    if witness is not None:
        print("  c =", ''.join(map(str,witness)),
              "equation-(1)-verified increments =", graph_certificate(witness))
```
