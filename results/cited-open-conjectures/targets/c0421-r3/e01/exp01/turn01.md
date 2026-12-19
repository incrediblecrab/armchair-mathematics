```python
import numpy as np
from sympy import isprime

print("m p n derivative_gap sign_lower_bound W_R later_removed W_n least_survivor F_n(c)", flush=True)
for m in range(2, 161):
    n, R = m*m, 2*m
    p = 2*n + 1
    if not isprime(p):
        continue

    # Differentiate the Q recurrence at 1, using Q_r(1) = 1.
    da = db = total = 0
    for r in range(1, R):
        da, db = db, ((2*r+1)*(db+(r & 1)) - r*da) * pow(r+1, -1, p) % p
        total += db
    gap = (total - n*pow(2, -1, p)) % p
    assert gap == (m*(m+1)*(4*m-1)//6) % p != 0

    x = np.arange(1, n+1, dtype=np.int64)
    square = np.zeros(p, dtype=bool)
    square[x*x % p] = True
    c = np.flatnonzero(~square[1:]).astype(np.int64) + 1
    assert len(c) == n
    T = sum(bool(square[2*r-1]) != bool(r & 1) for r in range(1, R+1))

    # B_r = r! Q_r. Record only the first vanishing row at each nonresidue.
    assert 2*p**3 < 2**63
    a = np.ones_like(c)
    b = np.ones_like(c)
    first = np.full(n, n+1, dtype=np.int64)
    for r in range(1, n):
        k = (2*r+1)*c if r & 1 else 2*r+1
        a, b = b, (k*b - (r*r % p)*a) % p
        first[(b == 0) & (first == n+1)] = r+1

    wr = int(np.count_nonzero(first > R))
    wn = int(np.count_nonzero(first > n))
    assert wr >= max(1, (T+1)//2)
    if not wn:
        print("COUNTEREXAMPLE", m, p, "certificate (c, first zero row):",
              list(zip(c.tolist(), first.tolist())), flush=True)
        break

    # Certify one survivor separately with the unscaled Q recurrence.
    w = int(c[first > n][0])
    u = v = product = 1
    for r in range(1, n):
        u, v = v, ((2*r+1)*(w if r & 1 else 1)*v-r*u)*pow(r+1, -1, p) % p
        product = product*v % p
    assert pow(w, n, p) == p-1 and product != 0
    print(m, p, n, gap, (T+1)//2, wr, wr-wn, wn, w, product, flush=True)
```
