```python
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import primerange

primes = [int(p) for p in primerange(3, 100001)]
first_hits = {}
stats = {}
witness = {}
covers = []

def certify_cover(p, hits):
    n = (p - 1) // 2
    assert len(hits) == n
    fact = [1] * p
    for i in range(1, p):
        fact[i] = fact[i - 1] * i % p
    invfact = [1] * p
    invfact[-1] = pow(fact[-1], -1, p)
    for i in range(p - 1, 0, -1):
        invfact[i - 1] = invfact[i] * i % p

    def choose(a, b):
        return fact[a] * invfact[b] * invfact[a - b] % p

    for c, r in hits.items():
        assert 1 <= c < p and pow(c, n, p) == p - 1 and 0 <= r <= n
        # Horner evaluation of 2^r Q_r(c) from the Legendre coefficients.
        v = 0
        for j in range(r // 2 + 1):
            t = choose(r, j) * choose(2*r - 2*j, r)
            v = (v*c + (-t if j & 1 else t)) % p
        assert v == 0, (p, c, r, v)
    covers.append(p)
    print("CERTIFIED COVER (p, c -> r):", p, hits, flush=True)

for p in primes:
    if p > 3000:
        break
    n = (p - 1) // 2
    cs = np.array([c for c in range(2, p) if pow(c, n, p) == p-1],
                  dtype=np.int64)
    assert len(cs) == n
    a = np.ones(n, dtype=np.int64)
    b = a.copy()
    first = np.full(n, -1, dtype=np.int64)
    I = 0
    for r in range(1, n):
        a, b = b, ((2*r + 1)*(cs if r & 1 else 1)*b - r*r*a) % p
        z = b == 0
        I += int(np.count_nonzero(z))
        first[z & (first == -1)] = r + 1
    hits = dict(zip(cs.tolist(), first.tolist()))
    first_hits[p] = hits
    live = cs[first == -1]
    stats[p] = (n, I, len(live))
    if len(live):
        witness[p] = int(live[0])
    else:
        certify_cover(p, hits)

max_I = max(Fraction(I, n) for n, I, W in stats.values())
min_W = min(Fraction(W, n) for n, I, W in stats.values())
imax = [p for p, (n, I, W) in stats.items() if Fraction(I, n) == max_I]
wmin = [p for p, (n, I, W) in stats.items() if Fraction(W, n) == min_W]
print("Full scans:", len(stats), "  entries below are (p, n, I, survivors)")
print("Max I/n:", max_I, [(p, *stats[p]) for p in imax])
print("Min survivors/n:", min_W, [(p, *stats[p]) for p in wmin])
print("I >= n:", [(p, *s) for p, s in stats.items() if s[1] >= s[0]])
for lo, hi in [(3, 100), (101, 1000), (1001, 3000)]:
    rows = [s for p, s in stats.items() if lo <= p <= hi]
    print("Band, primes, sum(n), sum(I), sum(survivors):",
          (lo, hi), len(rows), *map(sum, zip(*rows)), flush=True)

def first_zero(p, n, c):
    a = b = 1
    for r in range(1, n):
        a, b = b, ((2*r + 1)*(c if r & 1 else 1)*b - r*r*a) % p
        if b == 0:
            return r + 1
    return -1

attempts = {}
for p in primes:
    if p <= 3000:
        continue
    n = (p - 1) // 2
    hits = {}
    for c in range(2, p):
        if pow(c, n, p) != p - 1:
            continue
        r = first_zero(p, n, c)
        if r == -1:
            witness[p] = c
            attempts[p] = len(hits) + 1
            break
        hits[c] = r
    else:
        certify_cover(p, hits)

assert set(witness).isdisjoint(covers) and set(witness).union(covers) == set(primes)
print("All odd primes tested:", len(primes), "largest:", primes[-1],
      "with survivor:", len(witness), "certified covers:", covers)
print("Above 3000: number of primes by nonresidues tried:",
      sorted(Counter(attempts.values()).items()))

def survivor_certificate(p, c):
    n = (p - 1) // 2
    a = b = product = 1
    for r in range(1, n):
        a, b = b, (((2*r + 1)*(c if r & 1 else 1)*b - r*a)
                   * pow(r + 1, -1, p)) % p
        product = product * b % p
    euler = pow(c, n, p)
    assert euler == p - 1 and product != 0
    return p, n, c, euler, product

examples = set(imax + wmin + [primes[-1]])
if attempts:
    examples.add(max(attempts, key=attempts.get))
print("Witness certificates (p, n, c, c^n mod p, product Q_0..Q_n mod p):")
for p in sorted(examples.intersection(witness)):
    print(survivor_certificate(p, witness[p]))
```
