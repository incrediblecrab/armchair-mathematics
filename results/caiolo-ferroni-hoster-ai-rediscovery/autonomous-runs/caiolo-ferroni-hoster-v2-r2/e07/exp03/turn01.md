```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
from collections import Counter

def geometry(heavy):
    order = heavy + tuple(i for i in range(7) if i not in heavy)
    lines = [tuple((i+j) % 7 for j in (0, 1, 3)) for i in order]
    masks = [sum(1 << s for s in line) for line in lines]
    covers = [(s.bit_count(), tuple(i for i, L in enumerate(masks) if L & ~s))
              for s in range(128)]
    cap = (3, 3, 3, 1, 1, 1, 1)  # 3 denotes the whole heavy class
    ranks = {}
    for c in product(*(range(k+1) for k in cap)):
        owner = [-1]*7
        def augment(i, seen):
            for s in lines[i]:
                if s not in seen:
                    seen.add(s)
                    if owner[s] < 0 or augment(owner[s], seen):
                        owner[s] = i
                        return True
            return False
        r = sum(augment(i, set()) for i, k in enumerate(c) for _ in range(k))
        assert r == min(b + sum(c[i] for i in outside) for b, outside in covers)
        ranks[c] = r
    flats = sorted((c for c, r in ranks.items()
                    if all(ranks[c[:i]+(k+1,)+c[i+1:]] > r
                           for i, k in enumerate(c) if k < cap[i])),
                   key=lambda c: (ranks[c], c))
    idx = {c: i for i, c in enumerate(flats)}
    rows = []
    for v in flats:
        row = []
        for u in product(*(range(k+1) for k in v)):
            if u != v and u in idx:
                row.append((idx[u], ranks[u], *(4*v[i]+u[i] for i in range(3))))
        rows.append(row)
    rr = [ranks[v] for v in flats]
    assert rr[0] == 0 and rr[-1] == 7 and flats[-1] == cap
    print("heavy", heavy, "flat types by rank", [rr.count(i) for i in range(8)])
    return rr, rows

def direct(geom, pop):
    rr, rows = geom
    def weights(m):
        size = (0, 1, 2, m)
        return [comb(size[v], size[u]) if u <= v else 0
                for v in range(4) for u in range(4)]
    w0, w1, w2 = map(weights, pop)
    # Bottom row of D=C^{-1}; each weight counts subflats of a fixed upper flat.
    D = [[1]]
    for r, row in zip(rr[1:], rows[1:]):
        sums = [[0]*(k+1) for k in range(r)]
        for i, k, a, b, c in row:
            w = w0[a]*w1[b]*w2[c]
            q = sums[k]
            for j, d in enumerate(D[i]):
                q[j] += w*d
        f = [0]*(r+1)
        for k, q in enumerate(sums):
            gap = r-k
            sign = (-1)**(gap+1)
            for j, d in enumerate(q):
                for e in range(j, j+gap+1):
                    f[e] += sign*d
        D.append(f)
    # H*=D A, with A_g=(-x)^g.
    h = D[-1].copy()
    for i, k, a, b, c in rows[-1]:
        gap = 7-k
        w = (-1)**gap*w0[a]*w1[b]*w2[c]
        for j, d in enumerate(D[i]):
            h[j+gap] += w*d
    assert h.pop() == 0 and h == h[::-1]
    g = []
    for j in range(4):
        g.append(h[j] - sum(g[i]*comb(6-2*i, j-i) for i in range(j)))
    assert all(h[j] == sum(g[i]*comb(6-2*i, j-i) for i in range(4)
                            if 0 <= j-i <= 6-2*i) for j in range(7))
    return tuple(g)

def differences(table, side):
    for axis in range(3):
        out = {}
        for v in table:
            n = v[axis]
            out[v] = sum((-1)**(n-k)*comb(n, k)*table[v[:axis]+(k,)+v[axis+1:]]
                         for k in range(n+1))
        table = out
    return table

def interpolate(geom):
    nodes = {p: direct(geom, p) for p in combinations_with_replacement((3,4,5), 3)}
    ix = list(product(range(3), repeat=3))
    columns = [differences({v: nodes[tuple(sorted(k+3 for k in v))][j] for v in ix}, 3)
               for j in range(4)]
    return {v: tuple(col[v] for col in columns) for v in ix}

def evaluate(table, p):
    b = [[comb(m-3, k) for k in range(3)] for m in p]
    g = [0]*4
    for (i,j,k), c in table.items():
        w = b[0][i]*b[1][j]*b[2][k]
        for h in range(4):
            g[h] += w*c[h]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def margin(g):
    return Fraction(disc(g), (g[1]*g[2])**2)

geoms = [geometry(v) for v in ((0,4,6), (0,1,2))]
tables = [interpolate(geom) for geom in geoms]
grid = (3,4,5,8,16,32,64,256)
points = list(product(grid, repeat=3))
runs = []
for name, geom, table in zip(("concurrent", "triangle"), geoms, tables):
    print(name, "Newton coefficients in product binom(population-3,index) basis:")
    print([(v, table[v]) for v in combinations_with_replacement(range(3), 3)])
    for p in ((32,8,16), (256,256,256)):
        assert direct(geom, p) == evaluate(table, p)
    run = {p: evaluate(table, p) for p in points}
    runs.append(run)
    assert all(min(g) > 0 for g in run.values())
    margins = {p: margin(g) for p,g in run.items()}
    print("discriminant signs", Counter((d>0)-(d<0) for d in margins.values()))
    for label, fn in (("minimum", min), ("maximum", max)):
        p = fn(points, key=margins.get)
        print(label, p, "gamma", run[p], "disc", disc(run[p]), "margin", margins[p])
    hits = [p for p in points if disc(run[p]) < 0]
    if hits:
        import sympy as sp
        p = min(hits, key=lambda p: (sum(p), p))
        a,b,c,d = direct(geom, p)
        assert (a,b,c,d) == run[p]
        x = sp.symbols("x")
        H = sp.Poly(sum(z*x**i*(1+x)**(6-2*i) for i,z in enumerate((a,b,c,d))), x)
        Q = H.sqf_part()
        print("DIRECT HIT", name, p, H.all_coeffs(), "square-free degree", Q.degree(),
              "real roots", Q.count_roots(-sp.oo, sp.oo))

paired = {p: margin(runs[1][p])-margin(runs[0][p]) for p in points}
print("triangle minus concurrent margin signs", Counter((v>0)-(v<0) for v in paired.values()))
for fn in (min, max):
    p = fn(points, key=paired.get)
    print("paired extrema", p, "triangle minus concurrent", paired[p])
for m in (3,16,256):
    print("diagonal", m, [(r[(m,)*3], margin(r[(m,)*3])) for r in runs])

# Seek a certificate for all populations >=3 within the same two presentations.
# Binomial basis weights are nonnegative, with weight 1 at index (0,0,0).
qs = sorted({Fraction(i,j) for i in range(1,33) for j in range(1,65)},
            key=lambda q: (q.numerator+q.denominator, q))
def at_minus(g, q):
    a,b,c,d = g
    n,s = q.numerator,q.denominator
    return a*s**3 - b*n*s**2 + c*n*n*s - d*n**3

for name, table in zip(("concurrent", "triangle"), tables):
    nonzero = [g for g in table.values() if any(g)]
    lows = [q for q in qs if all(at_minus(g,q) < 0 for g in nonzero)]
    highs = [q for q in qs if all(at_minus(g,q) > 0 for g in nonzero)]
    pair = next(((l,h) for l in lows for h in highs if l < h), None)
    print(name, "nonzero Newton cubics", len(nonzero), "endpoint minima",
          min(g[0] for g in nonzero), min(g[3] for g in nonzero),
          "constant-index endpoints", (table[(0,0,0)][0],table[(0,0,0)][3]))
    if pair:
        l,h = pair
        print("all-population separators", -l, -h, "cleared sign bounds",
              max(at_minus(g,l) for g in nonzero), min(at_minus(g,h) for g in nonzero))
    else:
        # disc and B^2 C^2 have degree <=8 in each population.
        ds, bs = {}, {}
        for v in product(range(9), repeat=3):
            g = evaluate(table, tuple(k+3 for k in v))
            ds[v], bs[v] = disc(g), (g[1]*g[2])**2
        nd, nb = differences(ds,9), differences(bs,9)
        print("discriminant Newton signs", Counter((z>0)-(z<0) for z in nd.values()))
        if min(nb.values()) >= 0 and all(nd[v] >= 0 for v in nb if not nb[v]):
            print("all-population margin lower bound",
                  min(Fraction(nd[v],b) for v,b in nb.items() if b))
```
