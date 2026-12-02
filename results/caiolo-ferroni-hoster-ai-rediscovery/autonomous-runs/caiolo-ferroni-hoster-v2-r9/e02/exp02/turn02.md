```python
from itertools import product, combinations_with_replacement
from functools import cache
from collections import Counter
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

N = [sum(1 << ((i+j) % 7) for j in (0,1,3)) for i in range(7)]
shape = (4,)*7
profiles = np.indices(shape, dtype=np.int16).reshape(7,-1).T
outside = np.array([[int(bool(n & ~s)) for s in range(128)] for n in N],
                   dtype=np.int16)
sizes = np.array([s.bit_count() for s in range(128)], dtype=np.int16)
rank = (profiles @ outside + sizes).min(axis=1).reshape(shape)

# Three selected copies already exhaust a type's slots, so digit 3
# represents "full" for every multiplicity under consideration.
flat = np.ones(shape, dtype=bool)
for i in range(7):
    lo = (slice(None),)*i + (slice(3),)
    hi = (slice(None),)*i + (slice(1,4),)
    flat[lo] &= rank[hi] > rank[lo]
F = sorted((tuple(map(int,p)) for p in np.argwhere(flat)), key=lambda p: -int(rank[p]))
idx = {p:j for j,p in enumerate(F)}
r = [int(rank[p]) for p in F]
assert F[0] == (3,)*7 and F[-1] == (0,)*7 and r[0] == 7
print("flat profile counts by rank:", sorted(Counter(r).items()), flush=True)

# For fixed lower flat f, the only nonunit extension factors to upper
# profile g are n_i, C(n_i,2), or n_i-1. Going to full has factor one.
digits = {(0,1):1, (0,2):2, (1,2):3}
edges, codes = [], set()
for j,g in enumerate(F):
    groups = {}
    for f in product(*(range(v+1) for v in g)):
        i = idx.get(f)
        if i is None or i == j:
            continue
        d = r[j]-r[i]
        assert d > 0 and i > j
        c = sum(digits.get((a,b),0) << (2*k) for k,(a,b) in enumerate(zip(f,g)))
        groups.setdefault(d,[]).append((i,c))
        codes.add(c)
    edges.append(groups)

@cache
def direct(n):
    factors = [(1,m,comb(m,2),m-1) for m in n]
    weights = {c:prod(factors[k][(c >> (2*k)) & 3] for k in range(7)) for c in codes}
    # W H* = Z(-x); solve the actual polynomial top column, in Python integers.
    H = [[0]*(7-k) + [(-1)**(7-k)] for k in r]
    for j,groups in enumerate(edges):
        h = H[j]
        if j:
            leading = h.pop()
            assert leading == 0 and h == h[::-1]
        for d,targets in groups.items():
            step = [(-1)**(d+1)*sum(h[max(0,k-d):k+1]) for k in range(len(h)+d)]
            for i,c in targets:
                dest,w = H[i],weights[c]
                for k,v in enumerate(step):
                    dest[k] += w*v
    h = H[-1]
    g = []
    for k in range(4):
        g.append(h[k]-sum(v*comb(6-2*j,k-j) for j,v in enumerate(g)))
    assert h == [sum(v*comb(6-2*j,k-j) for j,v in enumerate(g) if 0 <= k-j <= 6-2*j)
                 for k in range(7)]
    return tuple(g),tuple(h)

def instance(layout,p):
    n = [3]*7
    for i,m in zip(layout,p):
        n[i] = m
    return tuple(n)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Twice the Lagrange basis at the shifted nodes 0,1,2.
L = ((2,-3,1),(0,4,-2),(0,-1,1))
I = list(product(range(3),repeat=3))
xyz = sp.symbols("u v w")
for layout in [(0,4,6),(0,1,2)]:
    grid = {p:direct(instance(layout,p))[0]
            for p in combinations_with_replacement(range(3,6),3)}
    print("layout",layout,"grid (triple: ascending G):",grid,flush=True)
    values = {a:grid[tuple(sorted(v+3 for v in a))] for a in I}
    # Each coordinate of a flag distinguishes at most two labels before full.
    # Thus C[e] is the exact coefficient vector of u^i v^j w^k in 8G.
    C = {e:tuple(sum(values[a][k]*prod(L[a[j]][e[j]] for j in range(3)) for a in I)
                 for k in range(4)) for e in I}
    def evaluate(p):
        z = tuple(m-3 for m in p)
        v = tuple(sum(C[e][k]*prod(x**j for x,j in zip(z,e)) for e in I) for k in range(4))
        assert not any(x % 8 for x in v)
        return tuple(x//8 for x in v)
    P = [sp.Poly.from_dict({e:C[e][k] for e in I},xyz,domain=sp.ZZ) for k in range(4)]
    D = disc(P).as_dict()
    print("8G, symmetric exponent representatives:",
          [(e,C[e]) for e in combinations_with_replacement(range(3),3)])
    print("disc(8G): nonzero/729, negative, least nonzero, constant:",
          len(D), sum(int(v)<0 for v in D.values()), min(D.values()), D.get((0,0,0),0))
    print("8G: minimum monomial coefficient in each t degree:",
          [min(c[k] for c in C.values()) for k in range(4)])

    def sign_margin(s,sign):
        p,q = s.numerator,s.denominator
        return min(sign*sum(v*p**k*q**(3-k) for k,v in enumerate(c)) for c in C.values())
    rats = sorted({Fraction(-p,q) for p in range(1,21) for q in range(1,21)},
                  key=lambda z:(abs(z.numerator)+z.denominator,z))
    plus = [(s,sign_margin(s,1)) for s in rats if sign_margin(s,1)>0]
    minus = [(s,sign_margin(s,-1)) for s in rats if sign_margin(s,-1)>0]
    print("uniform separators (+,-) with strict coefficient margins:",
          next(((a,b) for a in plus for b in minus if a[0]<b[0]),None))

    p = (10007,5,101)
    g,h = direct(instance(layout,p))
    assert g == evaluate(p)
    print("direct unequal triple, G, disc(G):",p,g,disc(g))
    sweep = list(combinations_with_replacement((3,4,5,8,17,101,10007,10**9+7),3))
    smallest = min((disc(evaluate(p)),p) for p in sweep)
    print("sweep size, minimum (disc(G), triple):",len(sweep),smallest,flush=True)
    if smallest[0] < 0:
        p = smallest[1]
        g,h = direct(instance(layout,p))
        assert g == evaluate(p) and disc(g) == smallest[0]
        x = sp.Symbol("x")
        Q = sp.Poly.from_list(h[::-1],x).sqf_part()
        print("candidate layout, multiplicities, H ascending, square-free degree, nonpositive roots:",
              layout,instance(layout,p),h,Q.degree(),Q.count_roots(-sp.oo,0),flush=True)
```
