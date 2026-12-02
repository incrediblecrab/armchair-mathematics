```python
from math import comb
from collections import Counter
import sympy as sp

n = 15
t = sp.symbols("t")

def single_line_gamma(k):
    # (a,b) counts the points of the complement C inside and outside the line.
    def rank_N(a, b):
        return min(3, min(a, 2) + b)

    column = {}
    for a in range(k + 1):
        for b in range(n - k + 1):
            r = rank_N(a, b)
            if (a and rank_N(a - 1, b) != r) or (b and rank_N(a, b - 1) != r):
                continue
            D = a + b - r  # dual corank of E\C
            h = [0] * D + [(-1)**D]
            for (i, j), (D1, h1) in column.items():
                if i > a or j > b:
                    continue
                d = D - D1
                assert d > 0
                w = (-1)**d * comb(a, i) * comb(b, j)
                for u, coeff in enumerate(h1):
                    for v in range(d + 1):
                        h[u + v] -= w * coeff
            if D:
                assert h.pop() == 0 and h == h[::-1]
            column[a, b] = D, h

    D, h = column[k, n - k]
    assert D == 12
    residual = h.copy()
    g = []
    for i in range(6):
        g.append(residual[i])
        for j in range(12 - 2*i):
            residual[i+j] -= g[-1] * comb(11 - 2*i, j)
    assert not any(residual)
    return tuple(g)

g0 = single_line_gamma(0)
assert g0[0] == comb(14, 11)
delta = [tuple(x-y for x, y in zip(single_line_gamma(k), g0)) for k in (3, 4, 5)]
print("G0 ascending:", g0)
for k, d in zip((3, 4, 5), delta):
    print("G%d-G0:" % k, d)

def gamma(c):
    return tuple(g0[i] + sum(c[j]*delta[j][i] for j in range(3)) for i in range(6))

def poly(g):
    return sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ)

counts = Counter()
bad = []
for c5 in range(3):
    for c4 in range(14 - c5):
        for c3 in range(14 - c5 - c4):
            c = (c3, c4, c5)
            p = poly(gamma(c))
            sf = p.sqf_part()
            assert sf.eval(0) != 0
            neg = sf.count_roots(-sp.oo, 0)
            counts[p.degree(), sf.degree(), neg] += 1
            if neg != sf.degree():
                bad.append((c, gamma(c), neg))
assert sum(counts.values()) == 274
print("(degree, square-free degree, negative Sturm count):", dict(counts))
print("deficits:", len(bad), bad[:3])

# Find common rational separators from the six vertices of the histogram polytope.
if counts == {(5, 5, 5): 274}:
    vertices = [(a, b, z) for z in (0, 2) for a, b in ((0, 0), (13-z, 0), (0, 13-z))]
    ps = [poly(gamma(c)) for c in vertices]
    isol = [[I for I, m in p.intervals(eps=sp.Rational(1, 10**10))] for p in ps]
    print("leading coefficient range:", min(p.LC() for p in ps), max(p.LC() for p in ps))
    for j in range(4):
        lo = max(I[j][1] for I in isol)
        hi = min(I[j+1][0] for I in isol)
        if lo >= hi:
            print("no certified common gap after root", j+1)
            continue
        for q in range(1, 100001):
            s = sp.Rational(sp.ceiling(q*hi)-1, q)
            if lo < s < hi:
                vals = [p.eval(s)*s.q**5 for p in ps]
                print("separator, min/max denominator^5 * G:", s, min(vals), max(vals))
                break
    print("constant coefficient range:", min(p.TC() for p in ps), max(p.TC() for p in ps))
```
