```python
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

@cache
def euler(j):
    a = [0] * max(1, j)
    for p in permutations(range(j)):
        a[sum(u > v for u, v in zip(p, p[1:]))] += 1
    return tuple(a)

@cache
def uniform(r, n, augmented=False):
    d = r - 1 + int(augmented)
    a = [comb(n - 1, r - 1)] + [0] * d
    for j in range(d):
        w = comb(n, j) * comb(n - j - 1, r - j - 1)
        for i, v in enumerate(euler(j)):
            for s in range(1, d - j + 1):
                a[i + s] += w * v
    return tuple(a)

def gamma(a):
    d = len(a) - 1
    residual = list(a)
    g = []
    for i in range(d // 2 + 1):
        v = residual[i]
        g.append(v)
        for j in range(d - 2*i + 1):
            residual[i+j] -= v * comb(d - 2*i, j)
    assert not any(residual)
    return tuple(g)

@cache
def Q(r, k):
    return tuple(u - comb(k, r-1)*v for u, v in
                 zip(uniform(r-1, k, True), uniform(r-1, r-1, True)))

# Independent calculation via the flag h-vector (Theorem 4.9).
def flag_gamma(r, n, h, t):
    def chains(k, ranks):
        v = 1
        for s in reversed(ranks):
            v *= comb(k, s)
            k = s
        return v

    ordinary = comb(n, r-1) - comb(h, r-1) - r*t
    assert ordinary >= 0
    full = (1 << (r-1)) - 1
    beta = []
    for mask in range(full + 1):
        ranks = [s for s in range(1, r) if mask & (1 << (s-1))]
        if ranks and ranks[-1] == r-1:
            L = ranks[:-1]
            v = ordinary*chains(r-1, L) + chains(h, L) + t*chains(r, L)
        else:
            v = chains(n, ranks)
        beta.append(v)
    for bit in range(r-1):
        for m in range(full + 1):
            if m & (1 << bit):
                beta[m] -= beta[m ^ (1 << bit)]
    g = [0, 0, 0]
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return tuple(g)

def disc(g):
    a, b, c = g
    return b*b - 4*a*c

for r in (5, 6):
    step = gamma(Q(r, r))
    grids = prefixes = decreasing = bad = 0
    minD = closest = min_separator = None
    for n in range(r+2, 25):
        # C is eligible iff its second-largest element is >= h.
        hist = [[0]*n for _ in range(n)]
        for C in combinations(range(n), r):
            hist[C[-2]][sum(C) % n] += 1
        counts = [0]*n
        for h in range(n-2, r-1, -1):
            counts = [x+y for x, y in zip(counts, hist[h])]
            assert sum(counts) == comb(n,r) - comb(h,r) - (n-h)*comb(h,r-1)
            T = max(counts)
            c = counts.index(T)
            baseH = tuple(x+y for x, y in zip(uniform(r,n), Q(r,h)))
            base = gamma(baseH)
            def G(t):
                return tuple(x+t*y for x, y in zip(base, step))
            assert flag_gamma(r,n,h,0) == base and flag_gamma(r,n,h,T) == G(T)
            grids += 1
            prev = None
            falls = True
            for t in range(T+1):
                g = G(t)
                assert min(g) > 0
                D = disc(g)
                where = (r,n,h,c,t,T)
                if minD is None or D < minD[0]:
                    minD = D, where, g, tuple(x+t*y for x,y in zip(baseH,Q(r,r)))
                if closest is None or D*closest[0].denominator < closest[0].numerator*g[1]**2:
                    closest = Fraction(D,g[1]**2), where, g
                sep = 4*g[1] - 16*g[0] - g[2]  # -16 G(-1/4)
                if min_separator is None or sep < min_separator[0]:
                    min_separator = sep, where, g
                if D < 0:
                    bad += 1
                if prev is not None and D >= prev:
                    falls = False
                prev = D
            decreasing += falls
            prefixes += T+1
    print("rank, grids, prefixes, negative D, strictly decreasing grids:",
          r, grids, prefixes, bad, decreasing)
    print("gamma increment per circuit-hyperplane:", step)
    print("locations are (r,n,h,c,t,T); H coefficients ascending")
    print("minimum D, location, gamma, H:", minD)
    print("minimum D/g1^2, location, gamma:", closest)
    print("minimum -16 G(-1/4), location, gamma:", min_separator)
```
