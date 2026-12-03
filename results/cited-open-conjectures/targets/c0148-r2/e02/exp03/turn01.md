```python
from itertools import product, accumulate
from math import comb
import numpy as np

def gt(x, y):
    # x is earlier in reading order; 2 and 3 are barred, 4 is infinity.
    return (x > y) or (x == y and x in (2, 3))

def inversions(row, south):
    return sum(gt(u, v) ^ gt(u, south[j]) ^ gt(v, south[j])
               for j, u in enumerate(row) for v in row[j+1:])

def divide(p, n):
    p = list(map(int, p))
    for _ in range(n):
        assert sum(p) == 0, "nonzero remainder at q=1"
        p = list(accumulate(p))[:-1]
    return p

def compute(mu, h):
    n = sum(mu)
    S = sum(i*w for i, w in enumerate(mu, 1))
    D = h*S + sum(comb(w, 2) for w in mu)
    # Each entry is a signed sum of at most 4^18 terms; division uses Python ints.
    assert 4**n < 2**63
    prev = {(4,)*mu[0]: np.zeros((n+1, D+1), dtype=np.int64)}
    next(iter(prev.values()))[0, 0] = 1
    for i, width in enumerate(mu):
        leg1 = [sum(w > j for w in mu[i:]) for j in range(width)]
        curr = {}
        for row in product(range(4), repeat=width):
            bars = sum(x >= 2 for x in row)
            z = sum(x % 2 for x in row)
            dest = np.zeros((n+1, D+1), dtype=np.int64)
            for south, source in prev.items():
                maj = sum(L for j, L in enumerate(leg1) if gt(row[j], south[j]))
                shift = inversions(row, south) + h*(bars + maj)
                dest[z:, shift:] += source[:n+1-z, :D+1-shift]
            curr[row] = -dest if bars % 2 else dest
        prev = curr

    num = np.stack(list(prev.values())).sum(axis=0)
    assert np.array_equal(num, num[::-1]), "two-variable symmetry failed"
    B = [divide(v, n) for v in num[:10]]

    # Independent z=0 check: Htilde_mu[1-u] at u=q^h, divided by (1-q)^n.
    principal = [1]
    for i, width in enumerate(mu, 1):
        for j in range(width):
            m = h*i + j
            v = [0]*(len(principal)+m-1)
            for k, c in enumerate(principal):
                for r in range(m):
                    v[k+r] += c
            principal = v
    assert principal == B[0]

    for a in (7, 8, 9):
        C = [x-y for x, y in zip(B[a], B[a-1])]
        nz = [d for d, c in enumerate(C) if c]
        neg = [d for d in nz if C[d] < 0]
        if not nz:
            print(mu, h, a, "identically zero")
            continue
        lo, hi = nz[0], nz[-1]
        print(mu, "h,a", h, a, "support endpoints", (lo, hi),
              "holes", hi-lo+1-len(nz), "negative count", len(neg),
              "endpoint coefficients", (C[lo], C[hi]),
              "palindromic", C[lo:hi+1] == C[lo:hi+1][::-1],
              "value at 1", sum(C))
        if neg or a == 9:
            d = neg[0] if neg else lo
            print("  (d, [q^d z^a]B, [q^d z^(a-1)]B, difference):",
                  (d, B[a][d], B[a-1][d], C[d]))

for mu in ((3,3,3,3,2,2,1,1), (3,3,3,3,3,2,1)):
    for h in (1, 2, 3):
        compute(mu, h)
```
