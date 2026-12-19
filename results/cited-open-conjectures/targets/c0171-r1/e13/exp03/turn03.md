```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt

# Resolve the 136 interval overlaps against the uncloned baseline.
# Radius cancels in this comparison, so no additional BFS is needed.
S = 10**12
M = (1, 2, 3, 4, 6, 8, 12, 16)

def features(n, k, l, t):
    tags = [0]*n
    for i in range(k):
        tags[2*i] = 1
    for j in range(l):
        tags[(t+2*j) % n] += 2
    pairs = Counter(tuple(sorted((u, v))) for u, v in zip(tags, tags[1:]+tags[:1]))
    return tuple(sorted(pairs.items())), tags.count(3)

def histogram(k, l, f, a, b):
    pairs, o = f
    d = (2, 2+a, 2+b, 2+a+b)
    h = Counter()
    for (u, v), c in pairs:
        h[d[u]*d[v]] += c
    for p, c in ((k*d[1], a*(k-o)), (k*d[3], a*o),
                 (l*d[2], b*(l-o)), (l*d[3], b*o)):
        if c:
            h[p] += c
    return h

@lru_cache(None)
def unit(p, scale):
    z = isqrt(scale*scale // p)
    return z, z + int(p*z*z != scale*scale)

def interval(h, scale):
    lo = hi = 0
    for p, c in h.items():
        a, b = unit(p, scale)
        if c < 0:
            a, b = b, a
        lo += c*a
        hi += c*b
    return lo, hi

def radicals(h):
    sig = Counter()
    for p, c in h.items():
        q = next(q for q in range(isqrt(p), 0, -1) if p % (q*q) == 0)
        s = p//(q*q)
        sig[s] += Fraction(c, q*s)
    return {s: c for s, c in sig.items() if c}

for n in (32, 48, 64, 96, 128):
    K = [k for k in (4, 8, 16, 32) if 2*k <= n]
    totals = Counter()
    for k, l in product(K, repeat=2):
        groups = Counter(features(n, k, l, t) for t in range(n))
        for f, copies in groups.items():
            base = histogram(k, l, f, 1, 1)
            bl, bu = interval(base, S)
            any_drop = False
            for a, b in product(M, repeat=2):
                if a == b == 1:
                    continue
                h = histogram(k, l, f, a, b)
                lo, hi = interval(h, S)
                if hi < bl:
                    sign = -1
                elif bu < lo:
                    sign = 1
                else:
                    h.subtract(base)
                    sign = 0
                    if radicals(h):
                        scale = S
                        while True:
                            lo, hi = interval(h, scale)
                            if hi < 0 or lo > 0:
                                sign = -1 if hi < 0 else 1
                                break
                            scale *= 1000
                    totals["overlap_resolved", sign] += copies
                totals[sign] += copies
                any_drop |= sign < 0
            totals["quotients admitting drop"] += any_drop*copies
    assert sum(totals[i] for i in (-1, 0, 1)) == 63*n*len(K)**2
    print(n, "R lower/equal/higher than (1,1):", [totals[i] for i in (-1,0,1)],
          "quotients admitting drop:", totals["quotients admitting drop"],
          "previously unresolved, now lower/equal/higher:",
          [totals["overlap_resolved",i] for i in (-1,0,1)], flush=True)

f = features(48, 4, 16, 2)
h = histogram(4, 16, f, 1, 2)
base = histogram(4, 16, f, 1, 1)
margin = radicals(h)
margin[1] = margin.get(1, 0)-10
h.subtract(base)
print("Closest previously certified strict-drop representative (48,4,16,2,1,2):")
print("margin coefficients of sqrt(s):", sorted(margin.items()))
print("R(cloned) - R(base) interval numerators over 10^12:", interval(h, S))
```
