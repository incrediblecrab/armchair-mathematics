```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, prod
import numpy as np
import sympy as sp

# Digit 3 denotes a full type. Capping its size at 3 preserves matching rank.
shape = (4,) * 7
profiles = np.indices(shape, dtype=np.int16).reshape(7, -1).T
N = [sum(1 << ((i+j) % 7) for j in (0, 1, 3)) for i in range(7)]
outside = np.array([[int(bool(n & ~s)) for s in range(128)] for n in N],
                   dtype=np.int16)
slot_sizes = np.array([s.bit_count() for s in range(128)], dtype=np.int16)
rank = (profiles @ outside + slot_sizes).min(axis=1).reshape(shape)
flat = np.ones(shape, dtype=bool)
for i in range(7):
    lo = (slice(None),)*i + (slice(0, 3),)
    hi = (slice(None),)*i + (slice(1, 4),)
    flat[lo] &= rank[hi] > rank[lo]

F = sorted((tuple(map(int, a)) for a in np.argwhere(flat)),
           key=lambda a: -int(rank[a]))
idx = {a: i for i, a in enumerate(F)}
r = [int(rank[a]) for a in F]
assert F[0] == (3,)*7 and F[-1] == (0,)*7 and r[0] == 7
print("flat profiles by rank:", sorted(Counter(r).items()), flush=True)

# For fixed lower flat f, the number of upper flats of profile g is a
# product. The only nonunit factors are n_i, binom(n_i,2), and n_i-1.
factor_code = {(0, 1): 1, (0, 2): 2, (1, 2): 3}
edges, codes = [], set()
for j, g in enumerate(F):
    groups = {}
    for f in product(*(range(v+1) for v in g)):
        i = idx.get(f)
        if i is None or i == j:
            continue
        d = r[j] - r[i]
        assert d > 0 and i > j
        code = sum(factor_code.get((a,b), 0) << (2*k)
                   for k, (a,b) in enumerate(zip(f,g)))
        codes.add(code)
        groups.setdefault(d, []).append((i, code))
    edges.append(groups)

@lru_cache(None)
def direct(n):
    factors = [(1, m, comb(m, 2), m-1) for m in n]
    weights = {c: prod(factors[k][(c >> (2*k)) & 3] for k in range(7))
               for c in codes}
    # W H* = Z(-x): initialize the top column to the RHS, then substitute.
    H = [[0]*(7-k) + [(-1)**(7-k)] for k in r]
    for j, groups in enumerate(edges):
        h = H[j]
        if r[j] < 7:
            assert h.pop() == 0 and h == h[::-1]
        for d, group in groups.items():
            step = [(-1)**(d+1) * sum(h[max(0,k-d):k+1])
                    for k in range(len(h)+d)]
            for i, c in group:
                w, a = weights[c], H[i]
                for k, v in enumerate(step):
                    a[k] += w*v
    h = H[-1]
    G = []
    for k in range(4):
        G.append(h[k] - sum(g*comb(6-2*j, k-j) for j,g in enumerate(G)))
    assert all(v == sum(g*comb(6-2*j, k-j) for j,g in enumerate(G)
                        if 0 <= k-j <= 6-2*j) for k,v in enumerate(h))
    return tuple(G), tuple(h)

def multiplicities(layout, triple):
    n = [3]*7
    for i, m in zip(layout, triple):
        n[i] = m
    return tuple(n)

def disc(g):
    a,b,c,d = g  # ascending coefficients; formula is invariant under reversal
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Twice the three Lagrange basis polynomials for shifted nodes 0,1,2.
L = ((2,-3,1), (0,4,-2), (0,-1,1))
I = list(product(range(3), repeat=3))
xyz = sp.symbols("u v w")
zero = (0,0,0)
t = sp.Symbol("t")

for layout in [(0,4,6), (0,1,2)]:
    grid = {p: direct(multiplicities(layout, p))[0]
            for p in combinations_with_replacement(range(3,6), 3)}
    print("\nlayout", layout, "grid (multiplicities : gamma, ascending):", flush=True)
    for p,g in grid.items():
        print(p, g)
    # S3 acts on the three distinguished Fano lines in either layout.
    values = {a: grid[tuple(sorted(v+3 for v in a))] for a in I}
    coeff = {}
    for e in I:
        coeff[e] = tuple(sum(values[a][k] * prod(L[a[j]][e[j]] for j in range(3))
                             for a in I) for k in range(4))
    P = [sp.Poly.from_dict({e: v[k] for e,v in coeff.items()}, xyz, domain=sp.ZZ)
         for k in range(4)]
    D = disc(P)  # discriminant of 8G, not of G
    dc = D.as_dict()
    print("8G shifted monomial coefficients, symmetric exponent representatives:")
    for e in combinations_with_replacement(range(3), 3):
        print(e, coeff[e])
    print("disc(8G): nonzero/729, least nonzero, negative count, constant:",
          len(dc), min(dc.values()), sum(int(v < 0) for v in map(int,dc.values())),
          dc.get(zero,0))
    print("minimum over 27 monomials for each 8G coefficient:",
          [min(v[k] for v in coeff.values()) for k in range(4)])

    # Seek a smaller exact certificate: fixed rational separators whose
    # evaluations have the prescribed sign coefficientwise on the orthant.
    def separator(s):
        p,q = s.numerator, s.denominator
        vals = {e: sum(g*p**k*q**(3-k) for k,g in enumerate(v))
                for e,v in coeff.items()}
        if vals[zero] > 0 and min(vals.values()) >= 0:
            return 1
        if vals[zero] < 0 and max(vals.values()) <= 0:
            return -1
        return 0
    rats = sorted({Fraction(-p,q) for p in range(1,25) for q in range(1,25)},
                  key=lambda z: (abs(z.numerator)+z.denominator, z))
    signs = {z: separator(z) for z in rats}
    pair = next(((a,b) for a in rats if signs[a] == 1
                 for b in rats if a < b and signs[b] == -1), None)
    print("uniform (+,-) separators:", pair)

    def evaluate(p):
        z = [v-3 for v in p]
        g8 = [sum(v[k]*prod(z[j]**e[j] for j in range(3))
                  for e,v in coeff.items()) for k in range(4)]
        assert all(v % 8 == 0 for v in g8)
        return tuple(v//8 for v in g8)
    stress = (10007,5,101)
    gs, hs = direct(multiplicities(layout, stress))
    assert gs == evaluate(stress)
    print("direct off-grid", stress, "G:", gs, "disc(G):", disc(gs))
    sweep = list(combinations_with_replacement((3,4,5,8,17,101,10007,10**9+7), 3))
    smallest = min((disc(evaluate(p)),p) for p in sweep)
    print("integer triples:", len(sweep), "minimum (disc(G), triple):", smallest)
    if smallest[0] < 0:
        p = smallest[1]
        g,h = direct(multiplicities(layout,p))
        assert g == evaluate(p) and disc(g) == smallest[0]
        H = sp.Poly.from_list(list(reversed(h)), t).sqf_part()
        print("candidate:", layout, p, "H ascending:", h, "square-free degree:",
              H.degree(), "distinct nonpositive roots:", H.count_roots(-sp.oo,0))
    print(flush=True)
```
