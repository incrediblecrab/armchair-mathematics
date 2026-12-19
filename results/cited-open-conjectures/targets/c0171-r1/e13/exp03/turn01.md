```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt

S = 10**18
M = (1, 2, 3, 4, 6, 8, 12, 16)

@lru_cache(None)
def unit(p, scale):
    z = isqrt(scale * scale // p)
    return z, z + int(z * z * p != scale * scale)

@lru_cache(32768)
def bounds(hist, rad, scale):
    lo = hi = -rad * scale
    for p, count in hist:
        a, b = unit(p, scale)
        lo += count * a
        hi += count * b
    return lo, hi

@lru_cache(None)
def square_parts(p):
    for q in range(isqrt(p), 0, -1):
        if p % (q*q) == 0:
            return q, p // (q*q)

@lru_cache(16384)
def radical(hist, rad):
    # Return coefficients of sqrt(s) for squarefree s, including s=1.
    terms = Counter({1: Fraction(-rad)})
    for p, count in hist:
        q, s = square_parts(p)
        terms[s] += Fraction(count, q*s)
    return tuple(sorted((s, c) for s, c in terms.items() if c))

def compare(x, y):
    a, b, h, r = x
    c, d, g, t = y
    if b < c: return -1
    if d < a: return 1
    if radical(h, r) == radical(g, t): return 0
    scale = S
    while True:
        scale *= 1000
        a, b = bounds(h, r, scale)
        c, d = bounds(g, t, scale)
        if b < c: return -1
        if d < a: return 1

def quotient_ecc(n, A, B):
    adj = [[(i-1) % n, (i+1) % n] for i in range(n)] + [list(A), list(B)]
    for i in A: adj[i].append(n)
    for i in B: adj[i].append(n+1)
    ecc = []
    for src in range(n+2):
        dist = [-1] * (n+2)
        dist[src] = 0
        queue = [src]
        for v in queue:
            for w in adj[v]:
                if dist[w] == -1:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        assert len(queue) == n+2
        ecc.append(dist[queue[-1]])
    return tuple(ecc)

best = {}
def record(key, value, params, ecc):
    old = best.get(key)
    cmp = -1 if old is None else compare(value, old[0])
    if cmp < 0:
        best[key] = [value, params, ecc, 1]
    elif cmp == 0:
        old[3] += 1

zero = (0, 0, (), 0)
total = quotients = negative = equality = lowered = lowered_quotients = 0
for n in (32, 48, 64, 96, 128):
    K = [k for k in (4, 8, 16, 32) if 2*k <= n]
    for k, l, t in product(K, K, range(n)):
        A = set(range(0, 2*k, 2))
        B = {(t + 2*j) % n for j in range(l)}
        overlap = len(A & B)
        ecc = quotient_ecc(n, A, B)
        rad = min(ecc)
        assert rad >= 2
        quotients += 1
        tags = [int(i in A) + 2*int(i in B) for i in range(n)]
        pairs = Counter(tuple(sorted((tags[i], tags[(i+1) % n]))) for i in range(n))
        any_drop = False
        for a, b in product(M, repeat=2):
            degree = (2, 2+a, 2+b, 2+a+b)
            hist = Counter()
            for (u, v), count in pairs.items():
                hist[degree[u]*degree[v]] += count
            for p, count in ((k*degree[1], a*(k-overlap)),
                             (k*degree[3], a*overlap),
                             (l*degree[2], b*(l-overlap)),
                             (l*degree[3], b*overlap)):
                if count:
                    hist[p] += count
            assert sum(hist.values()) == n + a*k + b*l
            h = tuple(sorted(hist.items()))
            value = (*bounds(h, rad, S), h, rad)
            params = (n, k, l, t, a, b)
            record("all", value, params, ecc)
            record(n, value, params, ecc)
            sign = compare(value, zero)
            negative += sign < 0
            equality += sign == 0
            total += 1
            if (a, b) == (1, 1):
                base = value
            else:
                record("cloned", value, params, ecc)
                if 0 < overlap < min(k, l):
                    record("cloned, neither contact set contains the other, overlap nonempty",
                           value, params, ecc)
                if compare(value, base) < 0:
                    any_drop = True
                    lowered += 1
                    record("cloning strictly lowered R versus (1,1)", value, params, ecc)
        lowered_quotients += any_drop

print("quotients, expanded tuples, negative, equality:", quotients, total, negative, equality)
print("strict drops versus (1,1): tuples, quotients admitting a drop:", lowered, lowered_quotients)
print("parameter order: (cycle length,k,l,t,hub multiplicity A,hub multiplicity B)")
for key in (32, 48, 64, 96, 128, "all", "cloned",
            "cloned, neither contact set contains the other, overlap nonempty",
            "cloning strictly lowered R versus (1,1)"):
    if key not in best:
        continue
    (lo, hi, h, rad), params, ecc, ties = best[key]
    print(key, "minimizer", params, "ties", ties, "rad", rad,
          "exact margin = sum c*sqrt(s), (s,c):",
          [(s, str(c)) for s, c in radical(h, rad)])
    if not isinstance(key, int):
        print("  degree-product edge counts:", h, "margin interval numerators:", (lo, hi),
              "denominator:", S, "eccentricity histogram:", sorted(Counter(ecc).items()))
        if key == "all":
            print("  eccentricities in cycle order, then hubs A,B:", ecc)
```
