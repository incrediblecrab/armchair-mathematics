```python
from math import comb
import sympy as s

k, p = s.symbols("k p")
R, m = 2*k + 3, 3*k + 2
for gap in (2, 3):
    offsets = (0, 1, gap)
    # P_r(X) = X^e Q_r(X^2), so 4Q'_r(1) = r(r+1) - 2e.
    D = -2*m
    degrees = []
    for h in offsets:
        r = R - h
        e = (3 - h) % 2
        degrees.append(s.expand((r - e)/2))
        D += r*(r + 1) - 2*e
    assert s.expand(sum(degrees) - m) == 0
    triple_D = s.expand((3*D).subs(k, (p - 5)/6))
    print("offsets:", offsets, "degrees:", degrees, "3*(4B'(1)-2m):", triple_D,
          "remainder mod p:", s.rem(triple_D, p, p))

def row_at_one(r, p):
    # Rodrigues' formula: descending coefficients of 2^r Q_r(C).
    d = r // 2
    a = [(-1)**j * comb(r, j) * comb(2*r - 2*j, r) for j in range(d + 1)]
    scale = pow(2, -r, p)
    assert a[0] % p != 0 and scale * sum(a) % p == 1
    return scale * sum((d - j)*v for j, v in enumerate(a)) % p

checks = []
for prime in s.primerange(12, 1000):
    if prime % 6 != 5:
        continue
    cutoff = 2*((prime - 5)//6) + 3
    slopes = [row_at_one(cutoff - h, prime) for h in range(4)]
    D = tuple((4*(slopes[0] + slopes[1] + slopes[h]) - (prime - 1)) % prime
              for h in (2, 3))
    assert tuple(3*d % prime for d in D) == (1, 11)
    checks.append((prime, *D))
print("Independent coefficient checks:", len(checks), "primes; (p, D_first, D_second):",
      checks[:5], "...", checks[-1])
```
