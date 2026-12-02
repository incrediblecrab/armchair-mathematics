```python
from math import comb, floor, isqrt
from functools import cache
import numpy as np
import sympy as sp

P, W = 10**9, 10**15

def quotient(k, s, t, r):
    a, b, d, e = s-1, k-s, t-r, k-t
    return [
        [0, a, b, 0, d, 0, r],
        [1, a-1, b, r, d, 0, 0],
        [1, a, b-1, 0, 0, 0, 0],
        [0, a, 0, r-1, d, e, 1],
        [1, a, 0, r, d-1, e, 0],
        [0, 0, 0, r, d, e-1, 0],
        [1, 0, 0, 1, 0, 0, 0],
    ]

def edge_classes(k, s, t, r):
    h = k-1
    D, E = h+t, h+s
    return [
        (comb(s, 2), D*D), (s*(k-s), D*h), (comb(k-s, 2), h*h),
        (comb(t, 2), E*E), (t*(k-t), E*h), (comb(k-t, 2), h*h),
        (s*t-r, D*E), (r, 2*D), (r, 2*E),
    ]

@cache
def weight(d):
    return isqrt(W*W // d)

def above(Q, u):
    # Number of quotient eigenvalues > u/P. The symmetric similar
    # matrix has the same leading principal minors, including signs.
    A = [[(u if i == j else 0) - P*v for j, v in enumerate(row)]
         for i, row in enumerate(Q)]
    prev, changes = 1, 0
    for h in range(7):
        row = A[h]
        cur = row[h]
        if cur == 0:
            return None
        changes += (cur > 0) != (prev > 0)
        for i in range(h+1, 7):
            v = A[i]
            z = v[h]
            for j in range(h+1, 7):
                v[j] = (cur*v[j] - z*row[j]) // prev
        prev = cur
    return changes

def gap_interval(k, s, t, r):
    Q = quotient(k, s, t, r)
    sizes = [1, s-1, k-s, r, t-r, k-t, r]
    assert all(sizes[i]*Q[i][j] == sizes[j]*Q[j][i]
               for i in range(7) for j in range(i))
    C = edge_classes(k, s, t, r)
    m = sum(n for n, d in C)
    assert 2*m == sum(w*sum(row) for w, row in zip(sizes, Q))
    Rlo = sum(n*weight(d) for n, d in C)
    Rhi = Rlo + m

    # Floating point only proposes brackets; both endpoints must pass
    # the exact integer inertia test. Nonquotient eigenvalues are < 1.
    A = np.array(Q)
    guess = floor(P*np.linalg.eigvalsh(np.sqrt(A*A.T))[-2])
    lo, hi = guess-1, guess+2
    while (v := above(Q, lo)) is None or v < 2:
        lo -= 1
    while (v := above(Q, hi)) is None or v > 1:
        hi += 1
    return Rlo-W-hi*(W//P), Rhi-W-lo*(W//P)

all_rows = []
print("Gap endpoints below are integer numerators over", W)
for k in range(4, 25):
    rows = []
    for s in range(2, k-1):
        for t in range(2, k-1):
            for r in range(1, t):
                L, H = gap_interval(k, s, t, r)
                rows.append((L, H, (k, s, t, r)))
    U = min(H for L, H, p in rows)
    print("k, cases, possible minimizers:", k, len(rows),
          [(p, L, H) for L, H, p in rows if L <= U])
    all_rows.extend(rows)

U = min(H for L, H, p in all_rows)
best = [(L, H, p) for L, H, p in all_rows if L <= U]
print("total, certified positive, certified negative, unresolved:",
      len(all_rows), sum(L > 0 for L, H, p in all_rows),
      sum(H < 0 for L, H, p in all_rows),
      sum(L <= 0 <= H for L, H, p in all_rows))
print("global minimum candidates:", best)
for L, H, p in best:
    print("parameters:", p)
    print("R =", sp.simplify(sum(n/sp.sqrt(d) for n, d in edge_classes(*p))))
    print("quotient characteristic polynomial =",
          sp.factor(sp.Matrix(quotient(*p)).charpoly().as_expr()))
```
