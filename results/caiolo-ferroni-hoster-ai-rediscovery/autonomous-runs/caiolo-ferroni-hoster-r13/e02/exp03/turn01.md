```python
from itertools import product, permutations, groupby
from math import comb
from fractions import Fraction
import sympy as sp

x = sp.Symbol("x")
caps = (2, 3, 4, 5, 7, 6)  # A, B, C, AB, BC, CA

def rank(t):
    a, b, c, u, v, w = t
    n = sum(t)
    return min(n, 2+n-a, 3+n-b, 4+n-c,
               5+c+v+w, 7+a+u+w, 6+b+u+v, 9)

def chow(sizes):
    domains = [tuple(range(min(n, cap))) + (n,) for n, cap in zip(sizes, caps)]
    weights = [{t: {s: comb(t, s) for s in domain if s <= t} for t in domain}
               for domain in domains]
    F = {}
    for t in product(*domains):  # Lexicographic order extends containment.
        r = rank(t)
        if any(t[i] < n and rank(t[:i] + (t[i]+1,) + t[i+1:]) == r
               for i, n in enumerate(sizes)):
            continue
        if r == 0:
            assert not any(t)
            F[t] = (1,)
            continue
        lower = [weights[i][t[i]] for i in range(6)]
        a, b, c, u, v, w = lower
        sums = [[0]*(k+1) for k in range(r)]
        for s in product(*lower):
            f = F.get(s)
            if f is None:
                continue
            k = len(f)-1
            q = a[s[0]]*b[s[1]]*c[s[2]]*u[s[3]]*v[s[4]]*w[s[5]]
            row = sums[k]
            for j, value in enumerate(f):
                row[j] += q*value
        # Proposition 4.6, grouped by the rank k of the proper subflat.
        p = [0]*(r+1)
        for k, row in enumerate(sums):
            d = r-k
            sign = (-1)**(d+1)
            for j, value in enumerate(row):
                for i in range(j, j+d+1):
                    p[i] += sign*value
        assert p == p[::-1]
        F[t] = tuple(p)
        if t == sizes:
            assert r == 9
            h = p.copy()
            xh = p.copy()
            for k, row in enumerate(sums):
                d = r-k
                for j, value in enumerate(row):
                    h[d+j] += (-1)**d * value
                    xh[j] += (-1)**d * value
            # The two forms of Proposition 4.7 must agree.
            assert h[-1] == 0 and xh == [0] + h[:-1]
            h = h[:-1]
            assert h == h[::-1]
            g = []
            for j in range(5):
                g.append(h[j] - sum(g[i]*comb(8-2*i, j-i) for i in range(j)))
            assert h == [sum(g[i]*comb(8-2*i, j-i) for i in range(5)
                             if 0 <= j-i <= 8-2*i) for j in range(9)]
            return len(F), tuple(h), tuple(g)
    raise AssertionError("top missing")

def sturm(coeff):
    p = sp.Poly.from_list(list(reversed(coeff)), x, domain=sp.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    def variations(values):
        signs = [1 if a > 0 else -1 for a in values if a != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (sf.degree(), variations(q.LC()*(-1)**q.degree() for q in chain),
            variations(q.eval(0) for q in chain))

def value_sign(g, t):
    a, b = t.numerator, t.denominator
    v = sum(c*a**i*b**(4-i) for i, c in enumerate(g))
    return (v > 0) - (v < 0)

def separators(rows):
    grid = sorted({-Fraction(a,b) for a in range(1,33) for b in range(1,129)})
    def common_sign(t):
        signs = {value_sign(g, t) for g in rows}
        return signs.pop() if len(signs) == 1 else 0
    runs = []
    for sign, pts in groupby(grid, key=common_sign):
        pts = list(pts)
        if sign:
            runs.append((sign, min(pts, key=lambda t: abs(t.numerator)+t.denominator)))
    return [(s, str(t)) for s,t in runs]

nflat, h0, g0 = chow((3,4,5,0,0,0))
assert nflat == 3*4*5 and h0[0] == 2*3*4
print("direct-sum control: gamma =", g0, flush=True)

all_g = []
for L in (2, 4, 16, 64):
    by_L = []
    margins = []
    for mixed in sorted(set(permutations((2,L,L*L)))):
        sizes = (3,4,5) + mixed
        nflat,h,g = chow(sizes)
        sg, sh = sturm(g), sturm(h)
        margin = 4*g[2]**2 - 9*g[1]*g[3]
        margins.append(Fraction(4*g[2]**2, 9*g[1]*g[3]))
        print("L", L, "mixed", mixed, "types", nflat, "gamma", g,
              "Newton sign", (margin>0)-(margin<0),
              "Sturm (sqf degree,V(-inf),V(0)): G,H", sg, sh, flush=True)
        if sh[1]-sh[2] != sh[0] or h[0] == 0:
            print("RECHECK FROM KERNEL:", sizes, "H ascending:", h, flush=True)
        by_L.append(g)
    print("L", L, "exact min,max Newton ratios:", str(min(margins)), str(max(margins)),
          "common sign witnesses", separators(by_L), flush=True)
    all_g.extend(by_L)
print("All", len(all_g), "common sign witnesses:", separators(all_g))
```
