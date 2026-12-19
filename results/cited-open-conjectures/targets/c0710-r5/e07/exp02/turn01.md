```python
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod

def hits(q, a):
    result = []
    for n in range(57):
        v = a + n*q
        r = isqrt(v)
        if r*r == v:
            result.append((n, r))
    return result

benchmark = hits(24, 1)
print("Benchmark (index, root):", benchmark)
target = len(benchmark) + 1
assert target == 13

# Encode the 16 CRT sign vectors by four bits; negation flips all bits.
pair_counts = Counter()
for subset in combinations(range(16), target):
    s = set(subset)
    pair_counts[sum(i in s and (15-i) in s for i in range(8))] += 1
print("Opposite-pair count : number of subsets:", dict(sorted(pair_counts.items())))
assert min(pair_counts) >= 5
assert 56**2 - 1 < 7*11*13*17

# For positive first root x, x <= 14*C-d implies d <= 14*C-1.
d_limit = 14*120*16 - 1
prime_limit = d_limit // (7*11*13)
primes = [p for p in range(7, prime_limit + 1)
          if all(p % k for k in range(2, isqrt(p) + 1))]
ds = sorted((prod(ps), ps) for ps in combinations(primes, 4)
            if prod(ps) <= d_limit)
print("Largest prime bound:", prime_limit, "eligible products:", ds)

total = Counter()
best = 0
witness = None
for t in range(1, 17):
    C = 120*t
    rows = []
    for d, _ in ds:
        xmax = 14*C - d
        if xmax < 1 or gcd(C, d) != 1:
            continue
        q = C*d
        hist = Counter()
        for x in range(1, xmax + 1):
            if gcd(x, q) != 1:
                continue
            h = hits(q, x*x)
            m = len(h)
            hist[m] += 1
            if m > best:
                best = m
                witness = (t, d, q, x, x*x, h)
        total.update(hist)
        rows.append((d, xmax, sum(hist.values()), max(hist)))
    print("t =", t, "(d, xmax, unit starts, max hits):", rows)

print("Total starts:", sum(total.values()), "exact hit histogram:", dict(sorted(total.items())))
print("Starts with >=13 hits:", sum(v for m, v in total.items() if m >= target))
print("Strongest scanned witness (t, d, q, x, a, hits):", witness)
```
