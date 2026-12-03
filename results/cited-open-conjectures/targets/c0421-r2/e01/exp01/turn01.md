```python
from math import gcd, isqrt
from fractions import Fraction
from collections import namedtuple
import numpy as np
from sympy import primerange

def class_number(p):
    # Primitive reduced positive forms (a,b,d) of discriminant -4p.
    h = 0
    for a in range(1, isqrt(4*p//3) + 1):
        for b in range(-a, a + 1):
            d, rem = divmod(b*b + 4*p, 4*a)
            if rem or d < a or gcd(gcd(a, b), d) != 1:
                continue
            if b < 0 and (abs(b) == a or a == d):
                continue
            h += 1
    return h

def gcd_degree(f, g, p):
    a, b = f.copy(), g.copy()  # coefficients in ascending order
    while b.size:
        inv = pow(int(b[-1]), -1, p)
        for i in range(a.size - 1, b.size - 2, -1):
            t = int(a[i]) * inv % p
            if t:
                piece = a[i + 1 - b.size:i + 1]
                piece[:] = (piece - t*b) % p
        a, b = b, np.trim_zeros(a[:b.size-1], "b")
    return a.size - 1

Row = namedtuple("Row", "p n h z_nm2 z_nm1 z_n missed_top3 survivors least_c product")
rows = []
for p in primerange(5, 5001):
    p = int(p)
    if p % 4 != 1:
        continue
    n = (p - 1)//2
    f = np.zeros(n + 1, dtype=np.int64)
    f[0] = f[n] = 1

    fac = [1]*p
    for i in range(1, p):
        fac[i] = fac[i-1]*i % p
    ifac = [1]*p
    ifac[-1] = pow(fac[-1], -1, p)
    for i in range(p-1, 0, -1):
        ifac[i-1] = ifac[i]*i % p

    z = []
    for r in range(n-2, n+1):
        # Rodrigues coefficient of Y^(r//2-k) in Q_r.
        scale = pow(2, -r, p)
        q = np.array([
            (-1 if k % 2 else 1)*scale*fac[2*r-2*k]
            * ifac[k]*ifac[r-k]*ifac[r-2*k] % p
            for k in range(r//2, -1, -1)
        ], dtype=np.int64)
        z.append(gcd_degree(f, q, p))

    # Independently strip roots in the split representation of F=Y^n+1.
    C = np.array([c for c in range(1, p) if pow(c, n, p) == p-1],
                 dtype=np.int64)
    assert C.size == n
    a = np.ones_like(C)  # Q_0
    b = np.ones_like(C)  # Q_1
    lower_product = np.ones_like(C)
    top_product = np.ones_like(C)
    killing_row = np.full(n, -1, dtype=np.int64)
    top_counts = [0, 0, 0]
    for r in range(2, n+1):
        inv = fac[r-1]*ifac[r] % p
        A, B = (2*r-1)*inv % p, (r-1)*inv % p
        a, b = b, ((A*b if r % 2 else A*b*C) - B*a) % p
        zero = b == 0
        killing_row[zero] = r
        if r >= n-2:
            assert not np.any((top_product == 0) & zero)
            top_counts[r-(n-2)] = int(np.count_nonzero(zero))
            top_product = top_product*b % p
        else:
            lower_product = lower_product*b % p
    assert top_counts == z
    missed = int(np.count_nonzero(top_product))
    assert missed == n - sum(z)
    product = top_product*lower_product % p
    live = np.flatnonzero(product)
    assert np.array_equal(product == 0, killing_row >= 0)
    if live.size:
        j = int(live[0])
        witness, cert = int(C[j]), int(product[j])
    else:
        witness = cert = None
        print("COUNTEREXAMPLE p =", p, "(nonresidue, killing index) =",
              list(zip(C.tolist(), killing_row.tolist())), flush=True)
    rows.append(Row(p, n, class_number(p), *z, missed, live.size, witness, cert))

print("Primes tested:", len(rows), "first/last:", rows[0].p, rows[-1].p)
print("Class-number mismatches:", [r for r in rows if 2*r.z_n != r.h])
print("Top-three covers:", [r.p for r in rows if not r.missed_top3])
print("Full covers:", [r.p for r in rows if not r.survivors])
print("Columns:", Row._fields)
for lo, hi in [(5, 99), (100, 999), (1000, 5000)]:
    group = [r for r in rows if lo <= r.p <= hi]
    top = min(group, key=lambda r: Fraction(r.missed_top3, r.n))
    full = min(group, key=lambda r: Fraction(r.survivors, r.n))
    print("Range", (lo, hi), "count", len(group),
          "closest top-three:", tuple(top), "closest full:", tuple(full))
    print("Totals (nonresidues, missed by top three, surviving all rows):",
          tuple(sum(getattr(r, field) for r in group)
                for field in ("n", "missed_top3", "survivors")))
print("Largest preceding-two hit count:",
      tuple(max(rows, key=lambda r: r.z_nm2 + r.z_nm1)))
print("Last prime:", tuple(rows[-1]))
```
