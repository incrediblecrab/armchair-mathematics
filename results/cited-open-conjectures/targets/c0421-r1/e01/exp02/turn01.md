```python
from math import gcd, isqrt
from fractions import Fraction
from sympy import primerange
import numpy as np

def class_number(p):
    # Reduced [a,2k,C] of discriminant -4p; count both signs unless on a boundary.
    h = 0
    for a in range(1, isqrt(4*p//3) + 1):
        for k in range(a//2 + 1):
            C, rem = divmod(p + k*k, a)
            if rem or C < a or gcd(gcd(a, 2*k), C) != 1:
                continue
            h += 1 if k == 0 or 2*k == a or a == C else 2
    return h

def scalar_certificate(p, c):
    m = (p-1)//2
    assert pow(c, m, p) == p-1
    a = b = product = 1
    for r in range(1, m):
        a, b = b, (((2*r+1)*(c if r % 2 else 1)*b - r*a)
                   * pow(r+1, -1, p)) % p
        if b == 0:
            return r+1, 0
        product = product*b % p
    return None, product

def test(p):
    m = (p-1)//2
    nonsquare = np.ones(p, dtype=bool)
    nonsquare[0] = False
    x = np.arange(1, m+1, dtype=np.int64)
    nonsquare[x*x % p] = False
    c = np.flatnonzero(nonsquare).astype(np.int64)
    assert len(c) == m

    # Y^m+1 splits simply on c, so counting zero entries gives exact gcd degrees.
    a = b = np.ones(m, dtype=np.int64)
    early = np.zeros(m, dtype=bool)
    top = np.zeros((3, m), dtype=bool)
    for r in range(1, m):
        inv = pow(r+1, -1, p)
        A, B = (2*r+1)*inv % p, -r*inv % p
        v = (A*b*c + B*a) % p if r % 2 else (A*b + B*a) % p
        a, b = b, v
        s = r+1
        if s >= m-2:
            top[s-(m-2)] = (b == 0)
        else:
            early |= (b == 0)

    d2, d1, d0 = map(int, top.sum(axis=1))
    residual = ~top.any(axis=0)
    R = int(residual.sum())
    assert R == m-d2-d1-d0, ("overlapping top rows", p)
    survivors = c[residual & ~early]
    U = len(survivors)
    h = class_number(p)
    if 2*d0 != h:
        print("CLASS NUMBER MISMATCH", p, d0, h, flush=True)
    if not U:
        cert = [(int(y), scalar_certificate(p, int(y))[0]) for y in c]
        assert all(r is not None for _, r in cert)
        print("COUNTEREXAMPLE p, (nonresidue, vanishing row):", p, cert, flush=True)
        return p, m, h, d2, d1, d0, R, U, None, 0
    w = int(survivors[0])
    zero, prod = scalar_certificate(p, w)
    assert zero is None and prod != 0
    return p, m, h, d2, d1, d0, R, U, w, prod

rows = [test(p) for p in primerange(5, 10001) if p % 4 == 1]
print("columns: p,m,h(-4p),d[m-2],d[m-1],d[m],three-row survivors,all-row survivors,least witness,product mod p")
for row in rows:
    if row[0] in (5, 13, 17, 29, 97, 997) or row == rows[-1]:
        print(row)
print("primes, class mismatches, three-row covers, all-row covers:",
      len(rows), sum(t[2] != 2*t[5] for t in rows),
      sum(t[6] == 0 for t in rows), sum(t[7] == 0 for t in rows))
for lo, hi in [(0, 100), (100, 1000), (1000, 5000), (5000, 10001)]:
    group = [t for t in rows if lo <= t[0] < hi]
    print("range", (lo, hi), "primes", len(group),
          "totals (nonresidues,d[m-2],d[m-1],d[m],three-row survivors,all-row survivors)",
          tuple(sum(t[i] for t in group) for i in (1, 3, 4, 5, 6, 7)))
    for i, label in [(6, "smallest three-row survivor fraction"), (7, "smallest all-row survivor fraction")]:
        t = min(group, key=lambda t: Fraction(t[i], t[1]))
        print(label, f"{t[i]}/{t[1]}", "at", t)
print("largest combined d[m-2]+d[m-1]:", max(rows, key=lambda t: t[3]+t[4]))
```
