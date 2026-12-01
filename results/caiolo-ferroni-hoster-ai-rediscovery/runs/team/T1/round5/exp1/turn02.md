```python
from functools import cache
from itertools import combinations
from fractions import Fraction
from math import comb

sizes = (3, 4, 6, 9)
pairs = tuple(combinations(range(4), 2))
blocks = tuple(((1 << n) - 1) << sum(sizes[:i]) for i, n in enumerate(sizes))
E = sum(blocks)
points = tuple(1 << i for i in range(sum(sizes)))

def direct(m):
    used = [0] * 4
    merges = []
    for (i, j), count in zip(pairs, m):
        for _ in range(count):
            H = E ^ (blocks[i] | blocks[j])
            for k in (i, j):
                assert used[k] < sizes[k]
                H |= 1 << (sum(sizes[:k]) + used[k])
                used[k] += 1
            merges.append(H)

    @cache
    def rank(X):
        q = sum(min(2, (X & B).bit_count()) for B in blocks)
        if q <= 5:
            return q
        return 5 if any(X & ~H == 0 for H in merges) else 6

    levels = [{0}] + [set() for _ in range(6)]
    for r in range(6):
        for F in levels[r]:
            outside = E ^ F
            while outside:
                X = F | (outside & -outside)
                assert rank(X) == r + 1
                C = X
                for p in points:
                    if not (X & p) and rank(X | p) == r + 1:
                        C |= p
                assert rank(C) == r + 1
                levels[r+1].add(C)
                outside &= ~C
    assert levels[6] == {E}
    rank.cache_clear()

    flats = [F for level in levels for F in sorted(level)]
    ranks = [r for r, level in enumerate(levels) for _ in level]
    below, polys = [], []
    for t, T in enumerate(flats):
        lower = [s for s in range(t) if flats[s] & ~T == 0]
        below.append(lower)
        if not t:
            polys.append([1])
            continue

        # Invert zeta down this column to obtain mu(F,T).
        mu = dict.fromkeys(lower, -1)
        for s in reversed(lower):
            for u in below[s]:
                mu[u] -= mu[s]

        # Theorem 4.1 grouped by penultimate flat, including the empty product.
        r = ranks[t]
        poly = [(-1)**r * mu[0]] + [0]*(r-1)
        for s in lower:
            d = r - ranks[s]
            w = (-1)**d * mu[s]
            assert w > 0
            for shift in range(1, d):
                for i, a in enumerate(polys[s]):
                    poly[i + shift] += w*a
        assert poly == poly[::-1]
        polys.append(poly)
    return tuple(map(len, levels)), tuple(polys[-1])

base = (1665, 40983, 65160)
singles = [(1625,39796,63012), (1641,40234,63752), (1650,40501,64232),
           (1649,40453,64122), (1655,40642,64476), (1659,40768,64712)]
cases = [((0,)*6, base)]
cases += [(tuple(int(i == j) for j in range(6)), g) for i, g in enumerate(singles)]
cases += [((3,0,0,1,0,0), (1529,36892,57678)),
          ((0,0,0,0,0,6), (1629,39693,62472))]
for m, g in cases:
    levels, h = direct(m)
    expected = tuple(sum(g[k] * comb(5-2*k, i-k) for k in range(3)
                         if 0 <= i-k <= 5-2*k) for i in range(6))
    assert h == expected
    print(m, "flats by rank:", levels, "direct H*:", h)

def cut(g):
    a,b,c = g
    return 16*a - 4*b + c

weights = [cut(g)-cut(base) for g in singles]
prices = (1440,520,316,0)
witness = (3,0,0,0,1,6)
assert all(w <= prices[i] + prices[j] for (i,j),w in zip(pairs,weights))
assert all(sum(t for t,edge in zip(witness,pairs) if i in edge) <= sizes[i]
           for i in range(4))
bound = cut(base) + sum(p*n for p,n in zip(prices,sizes))
assert bound == cut(base) + sum(t*w for t,w in zip(witness,weights))
print("16G(-1/4): base", cut(base), "edge increments", weights,
      "sharp capacity bound", bound, "attained at", witness)
```
