```python
from fractions import Fraction
from math import comb
import numpy as np
from sympy import Poly, primerange, symbols

z = symbols("z")
limit = 8192
records = []

def audit_gcd(p, h, traces, labels, first):
    Z = Poly(z, z, modulus=p)
    B = [(Z**h - 1).exquo(Z - 1), (Z**h + 1).exquo(Z + 1), Z**(2*h) + 1]
    for r in range((p - 1)//2 + 1):
        H = Poly.from_list([comb(r, j)**2 % p for j in range(r + 1)],
                           gens=z, modulus=p)
        for i in range(3):
            G = B[i].gcd(H)
            expected = Poly(1, z, modulus=p)
            for s in traces[(labels == i) & (first == r)].tolist():
                expected *= Z**2 - s*Z + 1
            assert G == expected, (p, r, i)
            B[i] = B[i].exquo(G)
    return [b.as_expr() for b in B]

def witness_product(p, c):
    a = b = product = 1
    for r in range(1, (p - 1)//2):
        a, b = b, ((2*r + 1)*(c if r % 2 else 1)*b - r*a)*pow(r + 1, -1, p) % p
        product = product*b % p
    return product

for p in primerange(3, limit + 1):
    if p % 8 != 3:
        continue
    t, h, m = (p - 3)//8, (p + 1)//4, (p - 1)//2

    # Since -1 is a nonsquare, -u^2 lists every nonresidue once for 1 <= u <= m.
    u = np.arange(1, m + 1, dtype=np.int64)
    c = (-u*u) % p
    # z and z^-1 comprise one quadratic factor Z^2-sZ+1, with s=z+z^-1.
    s = np.array([2*(v + 1)*pow(v - 1, -1, p) % p for v in c.tolist()],
                 dtype=np.int64)
    a, b = np.full_like(s, 2), s
    for bit in bin(h)[2:]:
        odd = (a*b - s) % p
        a, b = ((a*a - 2) % p, odd) if bit == "0" else (odd, (b*b - 2) % p)
    # a=z^h+z^-h is 2, -2, or 0 in the respective classes.
    assert np.all((a == 2) | (a == p - 2) | (a == 0))
    labels = np.where(a == 2, 0, np.where(a == p - 2, 1, 2))
    sizes = (t, t, h)
    assert np.bincount(labels, minlength=3).tolist() == list(sizes)

    # Factorwise gcd removal: the first zero deletes precisely Z^2-sZ+1.
    # Work with A_r=r! Q_r(c), whose scaling is invertible for every tested r.
    first = np.full(m, -1, dtype=np.int64)
    a = b = np.ones_like(c)
    for r in range(1, m):
        a, b = b, ((2*r + 1)*(c if r % 2 else 1)*b - (r*r % p)*a) % p
        first[(b == 0) & (first == -1)] = r + 1
    alive = first == -1
    counts = tuple(np.bincount(labels[alive], minlength=3).tolist())

    if p <= 83:
        residuals = audit_gcd(p, h, s, labels, first)
        if p <= 19:
            print("literal residual B_0,B_1,B_2:", p, residuals)
    if not any(counts):
        print("COUNTEREXAMPLE:", p, "certificate (c, first vanishing r):",
              sorted(zip(c.tolist(), first.tolist())))
        break

    # Give a directly reproducible witness in class 2 whenever it survives.
    i = 2 if counts[2] else next(j for j in range(2) if counts[j])
    v = int(c[alive & (labels == i)].min())
    product = witness_product(p, v)
    assert pow(v, m, p) == p - 1 and product != 0
    records.append((p, sizes, counts, (i, v, product)))

print("tested primes with survivors:", len(records))
if records:
    print("sample rows: (p, initial sizes, surviving inverse pairs, (class,c,product Q_r(c) mod p))")
    for row in (records[:7] + records[-3:]):
        print(row)
    for lower in (11, 1000):
        rows = [r for r in records if r[0] >= lower]
        if rows:
            for i in range(3):
                row = min(rows, key=lambda r: Fraction(r[2][i], r[1][i]))
                print("minimum survivor fraction, p >=", lower, "class", i,
                      Fraction(row[2][i], row[1][i]), "at", row)
    print("pooled survivors / candidates by class:",
          [(sum(r[2][i] for r in records), sum(r[1][i] for r in records))
           for i in range(3)])
    print("number of exhausted classes 0,1,2 among p > 3:",
          [sum(r[2][i] == 0 for r in records if r[0] > 3) for i in range(3)])
```
