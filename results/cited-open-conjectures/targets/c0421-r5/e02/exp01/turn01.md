```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
from sympy import primerange

def sweep(p):
    m = (p - 1) // 2
    c = np.array([x for x in range(1, p) if pow(x, m, p) == p - 1], dtype=np.int64)
    assert len(c) == m
    a = np.ones_like(c)
    b = a.copy()
    h = np.zeros(m, dtype=np.int32)
    first = np.full(m, -1, dtype=np.int32)
    for r in range(1, m):
        # The positive numerator is below p**3 + p**2, safely inside int64.
        t = b * (2*r + 1)
        if r & 1:
            t *= c
        t += a * (p - r*r % p)
        a, b = b, t % p
        z = np.flatnonzero(b == 0)
        if z.size:
            first[z[h[z] == 0]] = r + 1
            h[z] += 1
    assert np.array_equal(first == -1, h == 0)
    return c, h, first

def direct_evaluator(p):
    # 2^r Q_r has descending coefficients (-1)^k C(r,k) C(2r-2k,r).
    fact = [1] * p
    for j in range(1, p):
        fact[j] = fact[j-1] * j % p
    invfact = [1] * p
    invfact[-1] = pow(fact[-1], -1, p)
    for j in range(p-1, 0, -1):
        invfact[j-1] = invfact[j] * j % p

    def choose(n, k):
        return fact[n] * invfact[k] * invfact[n-k] % p

    @lru_cache(maxsize=32)
    def coeffs(r):
        return [(-1)**(k & 1) * choose(r, k) * choose(2*r-2*k, r) % p
                for k in range(r//2 + 1)]

    def Q(r, x):
        v = 0
        for d in coeffs(r):
            v = (v*x + d) % p
        return v * pow(2, -r, p) % p
    return Q

records = []
for p in map(int, primerange(3, 8193)):
    c, h, first = sweep(p)
    m, I, S = len(c), int(h.sum()), int(np.count_nonzero(h == 0))
    records.append((p, m, I, S))
    if S == 0:
        Q = direct_evaluator(p)
        cert = [(int(x), int(r)) for x, r in zip(c, first)]
        assert all(pow(x, m, p) == p-1 and Q(r, x) == 0 for x, r in cert)
        print("VERIFIED COVER (p, [(c,first_row)])", p, cert, flush=True)

ratio = lambda t: Fraction(t[2], t[1])
ranked = sorted(records, key=ratio, reverse=True)
high = [t for t in records if t[2] >= t[1]]
print("Tuple order: (p,m,I,survivors)")
print("Primes tested:", len(records), "last:", records[-1])
print("Top ten by exact I/m:", ranked[:10])
print("Maximum:", ratio(ranked[0]), "all maximizers:", [t for t in ranked if ratio(t) == ratio(ranked[0])])
print("Number with I>=m:", len(high), "smallest:", high[:1], "number with I>m:", sum(t[2] > t[1] for t in high))
print("Fewest survivors proportionally:", min(records, key=lambda t: Fraction(t[3], t[1])))
for lo, hi in [(3, 128), (129, 512), (513, 2048), (2049, 8192), (3, 8192)]:
    group = [t for t in records if lo <= t[0] <= hi]
    print("Range, #primes, sum m, sum I, sum survivors, max I/m:",
          (lo, hi), len(group), *(sum(t[j] for t in group) for j in (1, 2, 3)),
          max(map(ratio, group)))

for p, m, I, S in dict.fromkeys([ranked[0]] + high[:1]):
    c, h, first = sweep(p)
    print("Multiplicity histogram at", p, sorted(Counter(map(int, h)).items()))
    Q = direct_evaluator(p)
    if S:
        witness = int(c[h == 0][0])
        product = 1
        for r in range(m + 1):
            product = product * Q(r, witness) % p
        assert product and pow(witness, m, p) == p-1
        print("Direct-formula survivor (p,c,c^m,H_m(c)):", (p, witness, p-1, product))
    if m <= 128:
        hits = {int(x): [r for r in range(m+1) if Q(r, int(x)) == 0] for x in c}
        assert all(len(rows) == count and next(iter(rows), -1) == f
                   for rows, count, f in zip(hits.values(), h, first))
        print("Direct-formula nonempty hit lists:", {x: rows for x, rows in hits.items() if rows})
        print("Survivors:", [x for x, rows in hits.items() if not rows])
```
