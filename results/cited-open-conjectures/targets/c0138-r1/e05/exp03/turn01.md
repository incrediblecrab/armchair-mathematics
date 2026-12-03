```python
from math import gcd
from fractions import Fraction

LIMIT = 20_000
BASES = (2, 3, 5, 7)
BANDS = (31, 127, 511, 2047, 8191, LIMIT)

def exponent_convergents(p, q, h):
    # Older convergent A/B starts at infinity; current C/D starts at zero.
    A, B, C, D = 1, 0, 0, 1
    older_above = True
    while B + D <= LIMIT:
        cap = (LIMIT - B) // D

        def on_older_side(t):
            a, b = A + t*C, B + t*D
            # Equality is impossible: q > 1 and gcd(p,q) = 1.
            return (p**b < h**a * q**b) == older_above

        # The next partial quotient is the last t on the older side.
        lo, hi = 1, min(2, cap + 1)
        while on_older_side(hi):
            if hi == cap + 1:
                return  # The capped semiconvergent is not a convergent.
            lo, hi = hi, min(2*hi, cap + 1)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if on_older_side(mid):
                lo = mid
            else:
                hi = mid
        n, s = A + lo*C, B + lo*D
        assert abs(n*D - s*C) == 1 and s <= LIMIT
        yield n, s
        A, B, C, D = C, D, n, s
        older_above = not older_above

def floor_log2_ratio(u, v):
    e = u.bit_length() - v.bit_length()
    return e - ((u < (v << e)) if e >= 0 else ((u << -e) < v))

def better(x, y):
    if y is None or x[0] != y[0]:
        return y is None or x[0] > y[0]
    return x[1] * y[2] > y[1] * x[2]

counts = {h: [0, 0] for h in BASES}
band_counts = [0] * len(BANDS)
band_best = [None] * len(BANDS)
best = None
wins = equalities = 0

for q in range(2, 33):
    for p in range(q + 1, 2*q):
        for h in BASES:
            if gcd(p, h*q) != 1:
                continue
            counts[h][0] += 1
            for n, s in exponent_convergents(p, q, h):
                if s < 12 or not 2 <= n <= s - 2:
                    continue
                counts[h][1] += 1
                k = h**n
                x, y = p**s, k*q**s
                d, M = x - y, min(x, y)
                P = abs(d)*p*k*q
                u, v = M*M, P**3
                delta = u - v
                if delta > 0:
                    wins += 1
                    print("WIN (p,q,h,n,s):", (p, q, h, n, s), flush=True)
                equalities += (delta == 0)
                record = (floor_log2_ratio(u, v), u, v, (p, q, h, n, s))
                i = next(i for i, end in enumerate(BANDS) if s <= end)
                band_counts[i] += 1
                if better(record, band_best[i]):
                    band_best[i] = record
                if better(record, best):
                    best = record

print("h: [eligible (p,q), exponent convergents tested]", counts)
print("total tested, wins, equalities:", sum(band_counts), wins, equalities)
start = 12
for end, count, rec in zip(BANDS, band_counts, band_best):
    print("degree band, count, floor(log2(max R)), maximizing (p,q,h,n,s):",
          (start, end), count, (rec[0], rec[3]) if rec else None)
    start = end + 1

_, u, v, (p, q, h, n, s) = best
k = h**n
x, y = p**s, k*q**s
d, M = x - y, min(x, y)
P = abs(d)*p*k*q
print("overall maximizing (p,q,h,n,s):", (p, q, h, n, s))
print("k, signed d, M, P:", k, d, M, P)
print("exact M^2/P^3:", Fraction(u, v))
print("exact M^2-P^3:", u - v)
print("maximizer passes sufficient surd-convergence test |p/q-k^(1/s)| < 1/(2q^2):",
      (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s)
```
