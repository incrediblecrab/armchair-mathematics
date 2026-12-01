```python
from itertools import product
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

D = np.array(list(product(range(3), repeat=9)), dtype=np.int16)
n = len(D)
steps = [3**(8-j) for j in range(9)]
total = D.sum(axis=1)
grid = list(product(range(4), repeat=3))
lines8 = ("123", "456", "157", "247", "168", "348", "269", "359")
stable = [m for m in range(16) if not (m & (m << 1))]

def flats(lines):
    triples = [tuple(int(c)-1 for c in line) for line in lines]
    # At occupancies <= 2, only triple-line and whole-ground-set caps
    # can improve on the empty-set term in Edmonds' minimum.
    rank = np.minimum(total, 6)
    for t in triples:
        rank = np.minimum(rank, 4 + total - D[:, t].sum(axis=1))

    # Independent rank oracle: all unions of two admissible color classes.
    bad = {sum(1 << j for j in t) for t in triples}
    colors = [(sum(steps[j] for j in range(9) if m >> j & 1), m.bit_count())
              for m in range(512) if m.bit_count() <= 3 and m not in bad]
    check = np.zeros(n, dtype=np.int16)
    for u, k in colors:
        for v, l in colors:
            check[u+v] = k+l
    for j in range(9):
        t = check.reshape(3**j, 3, -1)
        np.maximum(t[:, 1], t[:, 0], out=t[:, 1])
        np.maximum(t[:, 2], t[:, 1], out=t[:, 2])
    assert np.array_equal(check, rank)

    closed = np.ones(n, dtype=bool)
    for j, step in enumerate(steps):
        ix = np.flatnonzero(D[:, j] < 2)
        closed[ix] &= rank[ix+step] > rank[ix]
    return [np.flatnonzero(closed & (rank == k)) for k in range(7)], rank

def zeta(v, sizes):
    # For a fixed upper flat, a lower singleton has s choices inside
    # a full coordinate, but just one inside a singleton coordinate.
    for j, s in enumerate(sizes):
        t = v.reshape(3**j, 3, -1)
        t[:, 2] += t[:, 0] + s*t[:, 1]
        t[:, 1] += t[:, 0]
    return v

def gamma(levels, abc):
    sizes = np.repeat(abc, 3)
    mult = np.where(D == 1, sizes, 1).prod(axis=1, dtype=np.int64)
    alpha = [1] + [0]*31
    def visit(last, mask, prefix):
        for j in range(last+1, 6):
            ix = levels[j]
            m = mask | (1 << (j-1))
            alpha[m] = int(prefix[ix] @ mult[ix])
            if j < 5:
                v = np.zeros(n, dtype=np.int64)
                v[ix] = prefix[ix]
                visit(j, m, zeta(v, sizes))
    visit(0, 0, np.ones(n, dtype=np.int64))
    beta = alpha.copy()
    for bit in (1, 2, 4, 8, 16):
        for m in range(32):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    assert min(beta) >= 0
    return tuple(sum(beta[31 ^ m] for m in stable if m.bit_count() == j)
                 for j in range(3))

def chow_recursion(levels, abc):
    # Propositions 4.6-4.7, with no flag h-vector or gamma conversion.
    sizes = np.repeat(abc, 3)
    aggregates = []
    for j, ix in enumerate(levels):
        v = np.zeros((n, 7), dtype=np.int64)
        if j == 0:
            v[ix, 0] = 1
        for i, agg in enumerate(aggregates):
            w = agg[ix, :i+1] * (-1 if (j-i) % 2 == 0 else 1)
            for k in range(j-i+1):
                v[ix, k:k+i+1] += w
        aggregates.append(zeta(v, sizes))
    h = [0]*7
    for i, agg in enumerate(aggregates):
        for k in range(i+1):
            h[6-i+k] += (-1)**(6-i) * int(agg[-1, k])
    assert h[6] == 0
    return tuple(h[:6])

def chow_from_gamma(g):
    return tuple(sum(g[j]*comb(5-2*j, k-j) for j in range(3)
                     if 0 <= k-j <= 5-2*j) for k in range(6))

# Six times the inverse Vandermonde matrix at 0,1,2,3.
V = ((6,0,0,0), (-11,18,-9,2), (6,-15,12,-3), (-1,3,-3,1))
A, B, C = syms = sp.symbols("A B C")

def interpolate(values, j):
    coeff = {}
    for i, k, l in grid:
        s = sum(V[i][p]*V[k][q]*V[l][r]*values[p,q,r][j] for p,q,r in grid)
        assert s % 216 == 0
        if s:
            coeff[i,k,l] = s//216
    return sp.Poly.from_dict(coeff, syms, domain=sp.ZZ)

def evaluate(p, abc):
    a,b,c = (t-2 for t in abc)
    return sum(int(v)*a**i*b**j*c**k for (i,j,k),v in p.terms())

def stats(p):
    vals = p.coeffs()
    return (len(vals), int(min(vals)), int(max(vals)),
            sum(int(v < 0) for v in map(int, vals)), int(p.TC()))

polys, ranks, grids = [], [], []
for name, lines in (("non-Pappus", lines8), ("Pappus", lines8+("789",))):
    levels, rank = flats(lines)
    ranks.append(rank)
    assert list(levels[0]) == [0] and list(levels[6]) == [n-1]
    values = {t: gamma(levels, tuple(x+2 for x in t)) for t in grid}
    grids.append(values)
    ps = [interpolate(values,j) for j in range(3)]
    polys.append(ps)
    for t, g in values.items():
        abc = tuple(x+2 for x in t)
        assert tuple(evaluate(p,abc) for p in ps) == g
    for abc in ((2,2,2), (3,4,5), (6,3,7)):
        g = tuple(evaluate(p,abc) for p in ps)
        h = chow_recursion(levels,abc)
        assert h == chow_from_gamma(g)
        print(name, abc, "gamma", g, "H* ascending", h)
    p0,p1,p2 = ps
    disc = p1*p1 - 4*p0*p2
    cut = 4*p1 - 16*p0 - p2
    print(name, "flat types by rank", [len(t) for t in levels])
    print("shifted stats (nonzero terms,min nonzero,max,negative count,constant)")
    for label,p in zip(("g0","g1","g2","discriminant","-16G(-1/4)"), ps+[disc,cut]):
        print(label, stats(p))
    ratios = [(Fraction(4*g[0]*g[2],g[1]**2),tuple(x+2 for x in t))
              for t,g in values.items()]
    print("grid collision ratio extrema", min(ratios), max(ratios))
    if min(disc.coeffs()) < 0:
        probe = (2,3,4,5,6,8,12,24,64,256,1024)
        for abc in product(probe,repeat=3):
            g = tuple(evaluate(p,abc) for p in ps)
            if g[1]**2 < 4*g[0]*g[2]:
                print("CANDIDATE", name, abc, g, chow_from_gamma(g),
                      "discriminant", g[1]**2-4*g[0]*g[2])
                break

assert np.array_equal(ranks[1], np.minimum(ranks[0], 4+D[:,:6].sum(axis=1)))
print("rank-switch types", int(np.count_nonzero(ranks[0] != ranks[1])))
print("non-Pappus minus Pappus gamma, A=a-2, B=b-2, C=c-2:")
for p,q in zip(*polys):
    print(sp.factor((p-q).as_expr()))
signs = []
for t in grid:
    g,h = grids[0][t], grids[1][t]
    signs.append(h[0]*h[2]*g[1]**2 - g[0]*g[2]*h[1]**2)
print("adding 789: collision ratio decreases/equal/increases",
      sum(v<0 for v in signs), signs.count(0), sum(v>0 for v in signs))
sym = all(len({p.coeff_monomial(t) for t in set(__import__('itertools').permutations(e))}) == 1
          for p in polys[1] for e in p.monoms())
print("Pappus symmetric in A,B,C:", sym)
if sym:
    print("Pappus monomial-symmetric basis: partition, (g0,g1,g2)")
    exps = {tuple(sorted(e, reverse=True)) for p in polys[1] for e in p.monoms()}
    for e in sorted(exps,key=lambda e:(sum(e),e)):
        print(e, tuple(int(p.coeff_monomial(e)) for p in polys[1]))
```
