```python
from itertools import combinations
from functools import cache
from math import comb
import sympy as sp

t, lam = sp.symbols("t lam")
edges = list(combinations(range(1, 6), 2))

def clique(vertices):
    return sum(1 << i for i, (a, b) in enumerate(edges)
               if a in vertices and b in vertices)

P, Q, S = map(clique, ((1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4)))
old = (1 << len(edges)) - 1

def graphic(mask):
    parts = [{i} for i in range(1, 6)]
    for j, (a, b) in enumerate(edges):
        if mask >> j & 1:
            A = next(C for C in parts if a in C)
            B = next(C for C in parts if b in C)
            if A != B:
                parts.remove(B)
                A.update(B)
    return 5 - len(parts)

rg = [graphic(X) for X in range(old + 1)]

@cache
def core_flats(m, n):
    size = 1 << (10 + m + n)
    ranks = []
    for X in range(size):
        F = X & old
        a = ((X >> 10) & ((1 << m) - 1)).bit_count()
        b = (X >> (10 + m)).bit_count()
        ranks.append(min(rg[F] + a + b, rg[F | P] + b,
                         rg[F | Q] + a, rg[F | P | Q]))
    flats = []
    for X, h in enumerate(ranks):
        missing = size - 1 - X
        while missing:
            bit = missing & -missing
            if ranks[X | bit] == h:
                break
            missing -= bit
        else:
            flats.append((X, h, 3 - rg[X & S]))
    return flats

@cache
def stir(n, k):
    if n == 0:
        return int(k == 0)
    if not 1 <= k <= n:
        return 0
    return k * stir(n - 1, k) + stir(n - 1, k - 1)

@cache
def coarsen(k, d, K, D):
    # d marked blocks merge in a prescribed pattern to D marked blocks.
    if not 0 <= K - D <= k - d:
        return 0
    return sum(comb(k - d, z) * stir(z, K - D) * D**(k - d - z)
               for z in range(K - D, k - d + 1))

def gamma(r, m, n):
    v = r - 4
    # Pair a core flat with a partition of the second clique agreeing on S.
    # Of its k blocks, d contain a separator vertex; the other blocks are unmarked.
    states = sorted(((u + v + d - k, X, k, d)
                     for X, u, d in core_flats(m, n)
                     for k in range(d, d + v + 1)), reverse=True)
    assert states[0][0] == r and states[1][0] < r and states[-1][0] == 0
    above = []
    for i, (u, X, k, d) in enumerate(states):
        row = []
        for j in range(i):
            w, Y, K, D = states[j]
            if u < w and X & Y == X:
                c = coarsen(k, d, K, D)
                if c:
                    row.append((j, w - u, c))
        above.append(row)

    # Pack flag f-numbers in disjoint binary fields, indexed by the rank mask.
    width = ((10 + comb(v + 3, 2) - 3 + m + n)**r).bit_length() + 1
    packed = []
    for row in above:
        packed.append(1 + sum(c * (packed[j] << (width * (1 << (states[j][0] - 1))))
                              for j, _, c in row if j != 0))
    h = r - 1
    full = (1 << h) - 1
    beta = [(packed[-1] >> (width * i)) & ((1 << width) - 1)
            for i in range(full + 1)]
    for i in range(h):
        for mask in range(full + 1):
            if mask & (1 << i):
                beta[mask] -= beta[mask ^ (1 << i)]
    assert min(beta) >= 0
    G = [0] * (h // 2 + 1)
    for missing in range(1 << (h - 1)):
        if not (missing & (missing << 1)):
            G[missing.bit_count()] += beta[full ^ missing]

    # Independent kernel inversion: V=(zeta^rev)^sgn, W=zeta^sgn,
    # K=V^{-1}W. Thus ((xV-W)/(x-1)) H*=V, including the diagonal.
    for x in range(r + 1):
        J = [(-1)**a * sum(x**b for b in range(a + 1)) for a in range(r + 1)]
        H = []
        for (u, _, _, _), row in zip(states, above):
            H.append((-x)**(r - u) - sum(c * J[gap] * H[j] for j, gap, c in row))
        assert H[-1] == sum(a * x**i * (1 + x)**(h - 2*i)
                            for i, a in enumerate(G))
    return tuple(G)

def separators(rows):
    polys = [sp.Poly.from_list(list(reversed(g)), t) for g in rows]
    deg = polys[0].degree()
    roots = [p.intervals(eps=sp.Rational(1, 10**8)) for p in polys]
    if not all(p.degree() == deg and len(rr) == deg and
               all(mult == 1 and hi < 0 for (lo, hi), mult in rr)
               for p, rr in zip(polys, roots)):
        return None
    points = []
    for i in range(1, deg):
        left = max(rr[i-1][0][1] for rr in roots)
        right = min(rr[i][0][0] for rr in roots)
        if left >= right:
            return None
        for q in range(1, 2001):
            point = sp.Rational(sp.ceiling(q * right) - 1, q)
            if left < point < right:
                break
        else:
            point = (left + right) / 2
        points.append(point)
    oriented = [min((-1)**deg * p.LC() * (-1)**deg for p in polys)]
    for i, z in enumerate(points, 1):
        oriented.append(min((-1)**(deg-i) * z.q**deg * p.eval(z) for p in polys))
    oriented.append(min(p.eval(0) for p in polys))
    assert min(oriented) > 0
    return points, oriented

indices = [(i, j) for i in range(3) for j in range(3) if i+j <= 3]
for r in (5, 9):
    g = {(i, j): gamma(r, i, j) for i, j in indices}
    D = {(i, j): tuple(sum((-1)**(i+j-a-b) * comb(i, a) * comb(j, b) * g[a, b][k]
                          for a in range(i+1) for b in range(j+1))
                       for k in range((r+1)//2)) for i, j in indices}
    for m, n in ((2, 2), (3, 2), (2, 3)):
        actual = gamma(r, m, n)
        assert actual == tuple(sum(comb(m, i)*comb(n, j)*D[i, j][k] for i, j in indices)
                               for k in range(len(actual)))
    print("rank", r, "Newton coefficient rows, ascending in t:", D, flush=True)
    pencil = sum((a+lam*b)*t**i for i, (a, b) in enumerate(zip(D[2, 1], D[1, 2])))
    disc = sp.Poly(sp.discriminant(pencil, t), lam)
    print("pencil leading coefficient:", sp.Poly(pencil, t).LC(),
          "discriminant coefficients ascending:", disc.all_coeffs()[::-1],
          "positive discriminant-root isolators:",
          disc.intervals(inf=0, eps=sp.Rational(1, 10**8)), flush=True)
    print("pencil endpoint separators:", separators([D[2, 1], D[1, 2]]),
          "all eight separators:", separators(list(D.values())), flush=True)
```
