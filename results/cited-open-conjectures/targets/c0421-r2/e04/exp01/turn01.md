```python
from fractions import Fraction
from sympy import primerange
import numpy as np

def scan(p):
    n = (p - 1) // 2
    nonsquare = np.ones(p, dtype=bool)
    t = np.arange(n + 1, dtype=np.int64)
    nonsquare[t*t % p] = False
    c = np.flatnonzero(nonsquare).astype(np.int64)
    assert len(c) == n

    prev = np.ones(n, dtype=np.int64)
    curr = prev.copy()
    k = np.zeros(n, dtype=np.int32)
    for r in range(1, n):
        inv = pow(r + 1, -1, p)
        a = (2*r + 1)*inv % p
        b = -r*inv % p
        term = a*curr
        if r % 2:
            term *= c
        prev, curr = curr, (term + b*prev) % p
        k += curr == 0

    S, D = int(k.sum()), int(np.count_nonzero(k))
    if D == n:
        return p, n, S, D, None, None

    w = int(c[np.flatnonzero(k == 0)[0]])
    assert pow(w, n, p) == p - 1
    # Recompute the certificate with h_r = r! Q_r(w), dividing only at the end.
    hprev = h = fac = numerator = denominator = 1
    for r in range(1, n):
        hprev, h = h, ((2*r + 1)*(w if r % 2 else 1)*h - r*r*hprev) % p
        fac = fac*(r + 1) % p
        numerator = numerator*h % p
        denominator = denominator*fac % p
    product = numerator*pow(denominator, -1, p) % p
    assert product != 0
    return p, n, S, D, w, product

def independent_remainder(p):
    # Rodrigues' coefficients, followed by multiplication modulo Y^n + 1.
    n = (p - 1) // 2
    fac = [1]
    for i in range(1, p):
        fac.append(i*fac[-1] % p)
    f = np.array(fac, dtype=np.int64)
    g = np.array([pow(v, -1, p) for v in fac], dtype=np.int64)
    rem = np.zeros(n, dtype=np.int64)
    rem[0] = 1
    for r in range(2, n + 1):
        j = np.arange(r//2 + 1, dtype=np.int64)
        coef = f[2*r - 2*j]*g[j] % p
        coef = coef*g[r-j] % p * g[r-2*j] % p
        coef = coef*pow(2, -r, p) % p
        coef[1::2] *= -1
        raw = np.convolve(rem, coef[::-1])
        rem = raw[:n].copy()
        rem[:len(raw)-n] -= raw[n:]
        rem %= p
    return [(int(i), int(rem[i])) for i in np.flatnonzero(rem)]

rows = [scan(int(p)) for p in primerange(3, 5001)]
assert len(rows) == 668
print("S >= n (p,n,S,D,c,product):", [x for x in rows if x[2] >= x[1]])
covers = [x[0] for x in rows if x[3] == x[1]]
print("D == n:", covers)
for p in covers:
    rem = independent_remainder(p)
    print("p, nonzero remainder coefficients (degree,value):", p, rem)
    assert not rem

for col, label in [(2, "S/n"), (3, "D/n")]:
    ratio = lambda x: Fraction(x[col], x[1])
    for name, fn in [("min", min), ("max", max)]:
        v = fn(map(ratio, rows))
        print(label, name, str(v), "attained at (p,n,S,D,c,product):",
              [x for x in rows if ratio(x) == v])
    print(label, "top five (p,n,S,D):",
          [x[:4] for x in sorted(rows, key=ratio, reverse=True)[:5]])

def totals(group):
    return (len(group), *(sum(x[i] for x in group) for i in (1, 2, 3)))

print("Totals (prime count, sum n, sum S, sum D):", totals(rows))
for lo in range(0, 5000, 1000):
    print((lo, lo+1000), totals([x for x in rows if lo < x[0] <= lo+1000]))
gap = [x for x in rows if x[0] > 4000]
print("Gap p == 3 mod 4:", totals([x for x in gap if x[0] % 4 == 3]))
print("Gap certificates p:c:product, least surviving c:")
for i in range(0, len(gap), 8):
    print(" ".join(f"{p}:{c}:{v}" for p, n, S, D, c, v in gap[i:i+8]))
```
