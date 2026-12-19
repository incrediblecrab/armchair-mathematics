```python
from fractions import Fraction
from time import monotonic
import numpy as np
from sympy import primerange

def scan(p):
    m = (p - 1) // 2
    cs = np.array([c for c in range(1, p) if pow(c, m, p) == p - 1],
                  dtype=np.int64)
    assert len(cs) == m
    zeros = [[] for _ in range(m)]
    prev = np.ones(m, dtype=np.int64)
    curr = prev.copy()
    tmp = np.empty_like(curr)

    for r in range(1, m):
        inv = pow(r + 1, -1, p)
        np.multiply(curr, ((2*r + 1) * inv) % p, out=tmp)
        if r & 1:
            tmp *= cs
        prev *= (-r * inv) % p
        prev += tmp  # less than p**3 + p**2, safely inside int64
        np.remainder(prev, p, out=prev)
        prev, curr = curr, prev
        for j in np.flatnonzero(curr == 0):
            zeros[j].append(r + 1)

    I = sum(map(len, zeros))
    D = sum(bool(rows) for rows in zeros)
    if D == m:
        print("FULL COVER: p =", p, "(c, first zero row) =",
              [(int(c), rows[0]) for c, rows in zip(cs, zeros)], flush=True)
        return p, m, I, D, None, None

    c = int(cs[next(j for j, rows in enumerate(zeros) if not rows)])
    a = b = B = 1
    for r in range(1, m):
        a, b = b, (((2*r + 1) * (c if r & 1 else 1) * b - r*a)
                   * pow(r + 1, -1, p)) % p
        B = B*b % p
    assert pow(c, m, p) == p - 1 and B != 0
    return p, m, I, D, c, B

def summarize(records):
    peak = max(records, key=lambda x: Fraction(x[2], x[1]))
    closest = max(records, key=lambda x: Fraction(x[3], x[1]))
    print("range, count:", (records[0][0], records[-1][0]), len(records))
    print("sum m, I, distinct hits:", tuple(sum(x[j] for x in records) for j in (1, 2, 3)))
    print("peak I/m:", Fraction(peak[2], peak[1]), peak)
    print("peak distinct/m:", Fraction(closest[3], closest[1]), closest)
    failures = [x for x in records if x[2] >= x[1]]
    print("I>=m count, first:", len(failures), next(iter(failures), None), flush=True)

primes = [int(p) for p in primerange(4097, 16385) if p % 8 == 7]
start = monotonic()
records = []
print("Record format: (p, m, I, distinct hits, survivor c, product B)", flush=True)
for p in primes:
    records.append(scan(p))
    if monotonic() - start > 240:
        break
summarize(records)
for lo, hi in [(4096, 8192), (8192, 12288), (12288, 16384)]:
    batch = [x for x in records if lo < x[0] <= hi]
    if batch:
        summarize(batch)
print("completed", len(records), "of", len(primes),
      "next prime", next(iter(primes[len(records):]), None))
```
