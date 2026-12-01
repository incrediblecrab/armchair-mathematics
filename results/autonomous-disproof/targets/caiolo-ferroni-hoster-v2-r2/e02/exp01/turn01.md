```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

# Eulerian polynomials, ascending coefficient order; A_0 = A_1 = 1.
A = [(1,), (1,)]
for s in range(2, 9):
    row = [0] * s
    for k, v in enumerate(A[-1]):
        row[k] += (k + 1) * v
        row[k + 1] += (s - 1 - k) * v
    A.append(tuple(row))

def uniform(s, n, augmented=False):
    d = s - 1 + int(augmented)
    p = [comb(n - 1, s - 1)] + [0] * d
    for j in range(d):
        w = comb(n, j) * comb(n - j - 1, s - j - 1)
        for k, v in enumerate(A[j]):
            for shift in range(1, d - j + 1):
                p[k + shift] += w * v
    return p

def gamma(p):
    residual = list(p)
    d = len(p) - 1
    g = []
    for i in range(d // 2 + 1):
        g.append(residual[i])
        for k in range(d - 2*i + 1):
            residual[i+k] -= g[-1] * comb(d - 2*i, k)
    assert not any(residual)
    return tuple(g)

def disc(g):
    a, b, c, d = g  # G(t) = a + bt + ct^2 + dt^3
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def sign(x):
    return int(x > 0) - int(x < 0)

def eval_sign(g, t):
    a, b, c, d = g
    u, v = t.numerator, t.denominator
    return sign(((d*u + c*v)*u + b*v*v)*u + a*v**3)

assert uniform(3, 4) == [3, 11, 3]
global_best = None
for r in (7, 8):
    boolean = uniform(r-1, r-1, True)
    def correction(j):
        return gamma([v - comb(j, r-1)*b
                      for v, b in zip(uniform(r-1, j, True), boolean)])
    step = correction(r)
    counts, trends = Counter(), Counter()
    best = first_bad = None
    endpoints = []
    all_positive = True
    for n in range(14, 21):
        u = gamma(uniform(r, n))
        code = [s for s in combinations(range(n), r) if sum(s) % n == 0]
        for h in range(r+1, n-2):
            # In lex order, these are exactly the sets with at least two elements outside B.
            eligible = [s for s in code if s[-2] >= h]
            limit = len(eligible)
            base = tuple(a+b for a, b in zip(u, correction(h)))
            counts["families"] += 1
            prev = None
            directions = set()
            for m in range(limit+1):
                g = tuple(a+m*b for a, b in zip(base, step))
                params = (r, n, h, m)
                counts["prefixes"] += 1
                all_positive &= min(g) > 0
                if m in (0, limit):
                    endpoints.append(g)
                if g[3] == 0:
                    counts["lower degree"] += 1
                    if g[2] and g[1]**2 < 4*g[0]*g[2] and first_bad is None:
                        first_bad = (params, g, g[1]**2 - 4*g[0]*g[2])
                    continue
                D = disc(g)
                counts[("cubic disc sign", sign(D))] += 1
                if D < 0 and first_bad is None:
                    first_bad = (params, g, D)
                ratio = Fraction(D, sum(g)**4)
                record = (ratio, params, g, D, limit)
                if best is None or record < best:
                    best = record
                if prev is not None:
                    directions.add(sign(ratio - prev))
                prev = ratio
            trends[tuple(sorted(directions))] += 1

    print("rank", r, "counts", dict(counts), "all coefficients positive", all_positive)
    print("minimum (disc/G(1)^4, (r,n,h,m), gamma, disc, max_m):", best)
    print("within-family normalized-disc step signs:", dict(trends))
    print("first negative-discriminant witness:", first_bad)
    if best is not None and (global_best is None or best < global_best):
        global_best = best

    # A compact certificate, if common separators exist: G is affine in m,
    # so strict signs at both endpoints hold for every intermediate prefix.
    grid = sorted(-Fraction(2)**e for e in range(-20, 13))
    pos = [t for t in grid if all(eval_sign(g, t) > 0 for g in endpoints)]
    neg = [t for t in grid if all(eval_sign(g, t) < 0 for g in endpoints)]
    pairs = [(p, q) for p in pos for q in neg if p < q]
    if pairs:
        p, q = min(pairs, key=lambda z: sum(abs(t.numerator) + t.denominator for t in z))
        print("common separators (+,-):", p, q,
              "minimum signed endpoint margins after clearing denominators:",
              *(min(s * sum(v*t.numerator**i*t.denominator**(3-i)
                            for i, v in enumerate(g)) for g in endpoints)
                for s, t in [(1, p), (-1, q)]))
print("global minimum:", global_best)
```
