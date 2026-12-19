```python
from fractions import Fraction
from math import isqrt
import numpy as np

def gf_coefficients(p, c):
    m = (p - 1) // 2
    acc = np.array([1], dtype=np.int64)
    base = np.array([1, -2*c % p, c], dtype=np.int64)
    e = m
    while e:
        if e & 1:
            acc = np.convolve(acc, base)[:m+1] % p
        e //= 2
        if e:
            base = np.convolve(base, base)[:m+1] % p
    return acc.tolist()

rows = []
gf_checks = 0
for p in range(3, 2049, 2):
    if any(p % d == 0 for d in range(3, isqrt(p) + 1, 2)):
        continue
    m = (p - 1) // 2
    cs = np.array([c for c in range(1, p) if pow(c, m, p) == p-1],
                  dtype=np.int64)
    assert len(cs) == m
    prev = np.ones_like(cs)
    curr = np.ones_like(cs)
    first = np.full_like(cs, -1)
    for r in range(1, m):
        factor = (2*r + 1) * (cs if r % 2 else 1)
        prev, curr = curr, (factor*curr - r*r*prev) % p
        first[(first == -1) & (curr == 0)] = r + 1

    live = np.flatnonzero(first == -1).tolist()
    dead = np.flatnonzero(first != -1).tolist()
    rows.append((p, len(live), m))
    # Independently check an actual witness for every prime, and the entire
    # first-zero table for small primes or any potential counterexample.
    checks = range(m) if p <= 31 or not live else live[:1] + dead[:1]
    for i in checks:
        c = int(cs[i])
        coeff = gf_coefficients(p, c)
        assert len(coeff) == m + 1
        z = next((r for r, v in enumerate(coeff) if v == 0), -1)
        assert z == first[i], (p, c, z, int(first[i]))
        gf_checks += 1
        if p == 13 and z == -1:
            q = [v * pow(c, -((r+1)//2), p) % p for r, v in enumerate(coeff)]
            print("p=13 survivor, Q_0 through Q_6:", c, q)
    if p == 13 or not live:
        print("p, first-zero pairs, survivors:", p,
              [(int(cs[i]), int(first[i])) for i in dead], cs[live].tolist())

minimum = min(Fraction(s, m) for _, s, m in rows)
print("primes, largest prime, counterexamples, GF checks:",
      len(rows), rows[-1][0], [p for p, s, m in rows if not s], gf_checks)
print("minimum survivor fraction:", minimum, "all attaining (p, survivors, m):",
      [row for row in rows if Fraction(row[1], row[2]) == minimum])
for lo, hi in [(3, 64), (65, 256), (257, 1024), (1025, 2048), (3, 2048)]:
    band = [(s, m) for p, s, m in rows if lo <= p <= hi]
    print("range, primes, survivors, nonresidues:", (lo, hi), len(band),
          sum(s for s, m in band), sum(m for s, m in band))
```
