```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial
from sympy import Poly, ZZ, oo, symbols

z = symbols("z")

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k * S(n - 1, k) + S(n - 1, k - 1)

def gamma(r, s=None):
    n, L = r + 2, r - 1
    full = (1 << L) - 1
    alpha = []
    for mask in range(full + 1):
        ranks = [k for k in range(1, r) if mask & (1 << (k - 1))]
        if s is None:
            i, ways = n, 1
            for k in ranks:
                ways *= S(i, n - k)
                i = n - k
            alpha.append(ways)
        elif not ranks or ranks[-1] != L:
            alpha.append(0)
        else:
            dist = {(s, n - s): 1}
            for k in ranks[:-1]:
                h = n - k
                nxt = defaultdict(int)
                for (i, j), ways in dist.items():
                    for a in range(max(1, h - j), min(i, h - 1) + 1):
                        b = h - a
                        nxt[a, b] += ways * S(i, a) * S(j, b)
                dist = nxt
            alpha.append(sum(w * (1 - S(i, 2) - S(j, 2))
                             for (i, j), w in dist.items()))
    beta = alpha.copy()
    for k in range(L):
        bit = 1 << k
        for mask in range(full + 1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0] * (L // 2 + 1)
    for mask in range(1 << (L - 1)):
        if not (mask & (mask << 1)):
            g[mask.bit_count()] += beta[full ^ mask]
    return tuple(g)

@cache
def root_test(g):
    P = Poly.from_list(g[::-1], gens=z, domain=ZZ)
    Q = P.sqf_part()
    return Q.degree(), int(Q.count_roots(-oo, 0))

def scaled_eval(g, h):
    p, q = -h.numerator, h.denominator
    return sum(c * p**j * q**(len(g) - 1 - j) for j, c in enumerate(g))

def separators(corners, d):
    points = sorted({Fraction(p, q) for p in range(1, 41) for q in range(1, 65)})
    best = [(0, ())] + [None] * (d - 1)
    for h in points:
        vals = [scaled_eval(g, h) for g in corners]
        for j in range(d - 1, 0, -1):
            if best[j - 1] is not None and min((-1)**j * v for v in vals) > 0:
                cost, path = best[j - 1]
                cand = (cost + h.numerator + h.denominator, path + (h,))
                if best[j] is None or cand < best[j]:
                    best[j] = cand
    if best[-1] is None:
        return None
    return [(str(-h), min((-1)**j * scaled_eval(g, h) for g in corners))
            for j, h in enumerate(best[-1][1], 1)]

for r in (7, 9):
    n, d = r + 2, (r - 1) // 2
    sizes = range(2, n // 2 + 1)
    base = gamma(r)
    delta = {s: gamma(r, s) for s in sizes}
    f = factorial(n - 1)
    assert base[0] == sum(f // j for j in range(1, n)) - f
    assert all(v[0] == -factorial(s - 1) * factorial(n - s - 1)
               for s, v in delta.items())
    print("rank", r, "base", base, "single-merge deltas", delta, flush=True)
    corners, seen, hist = set(), set(), Counter()
    grid_counts, min_disc, hits = {}, None, []
    for s, t in combinations(sizes, 2):
        U, V = comb(n - 3, s - 2), comb(n - 3, t - 1)
        grid_counts[s, t] = (U + 1) * (V + 1)
        for u in range(U + 1):
            for v in range(V + 1):
                g = tuple(a + u*b + v*c for a, b, c in zip(base, delta[s], delta[t]))
                if u in (0, U) and v in (0, V):
                    corners.add(g)
                seen.add(g)
                test = root_test(g)
                hist[test] += 1
                if test[0] != test[1] or min(g) <= 0:
                    hits.append(((r, s, t, u, v), g, test))
                if d == 3:
                    a, b, c, e = g
                    disc = b*b*c*c - 4*a*c**3 - 4*b**3*e - 27*a*a*e*e + 18*a*b*c*e
                    item = (disc, (r, s, t, u, v))
                    min_disc = item if min_disc is None else min(min_disc, item)
    print("grid counts", grid_counts, "total", sum(hist.values()), "distinct polynomials", len(seen))
    print("(square-free degree, negative Sturm count):", dict(hist), "first hits", hits[:3])
    print("minimum constant and leading coefficients:", min(g[0] for g in corners),
          min(g[-1] for g in corners))
    print("common interior separators and minimum signed denominator-cleared corner values:",
          separators(corners, d))
    if min_disc is not None:
        print("minimum cubic discriminant and witness:", min_disc)
```
