```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import sympy as sp

t = sp.symbols("t")
P = [0 if s == 0 else 2 if s.bit_count() == 1 else
     3 if s.bit_count() == 2 and s != 12 else 4 for s in range(16)]
assert all(P[i] + P[j] >= P[i | j] + P[i & j] for i, j in product(range(16), repeat=2))

def rank(k, c):
    a, b, d, e = c
    h = sum(c)
    return min(4*k, h, 2*k + h - max(c),
               3*k + h - max(a+b, a+d, a+e, b+d, b+e))

def solve(k, a, b):
    m, R = 2*k, 4*k
    n = (m+a, m, m+b, m)
    levels = [(*range(m), ni) for ni in n]
    flats = {}
    for c in product(*levels):
        r = rank(k, c)
        if all(c[i] == n[i] or rank(k, c[:i] + (c[i]+1,) + c[i+1:]) > r
               for i in range(4)):
            flats[c] = r
    assert flats[n] == R and flats[(0,)*4] == 0

    # W h = Y_{.,top}; strict upper entries of W are
    # Z_cd (-1)^gap (1+x+...+x^gap). Push each solved row to its subflats.
    h = {c: [0]*(R-r)+[(-1)**(R-r)] for c, r in flats.items()}
    for d, rd in sorted(flats.items(), key=lambda z: -z[1]):
        hd = h[d]
        if rd != R:
            assert hd[-1] == 0 and hd[:-1] == hd[-2::-1]
            hd = hd[:-1]
        factors = {}
        for gap in range(1, rd+1):
            L = [0]*(len(hd)+gap)
            for i, v in enumerate(hd):
                for j in range(i, i+gap+1):
                    L[j] += v
            factors[gap] = L
        lowers = [[(u, comb(ni-u, v-u)) for u in vals if u <= v]
                  for v, vals, ni in zip(d, levels, n)]
        for (u0,z0),(u1,z1),(u2,z2),(u3,z3) in product(*lowers):
            c = (u0,u1,u2,u3)
            if c == d or c not in flats:
                continue
            gap = rd - flats[c]
            assert gap > 0
            z = (1 if gap % 2 else -1)*z0*z1*z2*z3
            hc = h[c]
            for i, v in enumerate(factors[gap]):
                hc[i] += z*v

    H = h[(0,)*4][:-1]
    g = []
    for i in range((R-1)//2+1):
        g.append(H[i] - sum(v*comb(R-1-2*j, i-j) for j,v in enumerate(g)))
    assert all(H[i] == sum(v*comb(R-1-2*j, i-j) for j,v in enumerate(g)
                           if 0 <= i-j <= R-1-2*j) for i in range(R))

    # Independent constant-term check: alternating sum over spanning subsets.
    signed = [[(-1)**j*comb(ni,j) for j in range(ni+1)] for ni in n]
    mu = sum(prod(s[j] for s,j in zip(signed,c))
             for c in product(*(range(ni+1) for ni in n)) if rank(k,c) == R)
    assert H[0] == (-1)**R*mu
    return len(flats), g

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(i != j for i,j in zip(signs, signs[1:]))

def scaled(g, u):
    p, q = u.numerator, u.denominator
    return sum(v*p**i*q**(len(g)-1-i) for i,v in enumerate(g))

for k in (2,3):
    polys = []
    for a,b in product((0,4,32), repeat=2):
        N, g = solve(k,a,b)
        G = sp.Poly.from_list(g[::-1], gens=t, domain=sp.QQ)
        Q = G.sqf_part()
        st = Q.sturm()
        V = (variations([(-1)**f.degree()*f.LC() for f in st]),
             variations([f.eval(0) for f in st]),
             variations([f.LC() for f in st]))
        print((k,a,b), "types", N, "gamma", tuple(g), "sqfree_deg", Q.degree(),
              "V(-inf,0,+inf)", V,
              "disc=" + str(G.discriminant()) if k == 2 else "", flush=True)
        polys.append(g)
    d = len(polys[0])-1
    grid = sorted({Fraction(j,4)*Fraction(2)**e for e in range(-30,20)
                   for j in (4,5,6,7)})
    for coarse in (True,False):
        seps = []
        for u in grid:
            if coarse and (u.numerator.bit_count() != 1 or u.denominator.bit_count() != 1):
                continue
            s = (-1)**(len(seps)+1)
            if all(s*scaled(g,-u) > 0 for g in polys):
                seps.append(-u)
                if len(seps) == d-1:
                    break
        if len(seps) == d-1:
            print("k", k, "common separators from 0 outward", list(map(str,seps)),
                  "minimum signed cleared evaluations",
                  [min((-1)**j*scaled(g,u) for g in polys) for j,u in enumerate(seps,1)],
                  flush=True)
            break
```
