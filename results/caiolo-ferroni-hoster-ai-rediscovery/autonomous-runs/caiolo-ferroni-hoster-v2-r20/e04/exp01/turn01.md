```python
from functools import cache
from itertools import combinations, product
from fractions import Fraction
from math import prod
import sympy as sp

X = range(5)  # 0..3 for interpolation; 4 is an independent evaluation.
Z = sp.Symbol("z")

def evaluate(a, b, keep12, k):
    n = 5 + a + b
    r = n - 1
    full = (1 << n) - 1
    edges = set(combinations(range(5), 2))
    edges.update(combinations((0, 1, *range(5, 5+a)), 2))
    edges.update(combinations((2, 3, 4, *range(5+a, n)), 2))
    edges.difference_update(list(combinations((2, 3, 4), 2))[:k])
    if not keep12:
        edges.remove((0, 1))

    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    nbr = [0] * (full + 1)
    connected = [False] * (full + 1)
    for s in range(1, full + 1):
        bit = s & -s
        nbr[s] = nbr[s ^ bit] | adj[bit.bit_length() - 1]
        reached = bit
        while (more := (nbr[reached] & s) & ~reached):
            reached |= more
        connected[s] = reached == s
    assert connected[full]

    @cache
    def partitions(s):
        if not s:
            return [()]
        out = []
        first = s & -s
        block = s
        while block:
            if block & first and connected[block]:
                out.extend((block,) + tail for tail in partitions(s ^ block))
            block = (block - 1) & s
        return out

    def code(p):
        return sum(1 << block for block in p)

    @cache
    def refinements(block):
        return [code(p) for p in partitions(block)]

    flats = sorted(partitions(full), key=len, reverse=True)
    F = {}
    totals = [[0] * len(X) for _ in range(r + 1)]
    weight = [[-(-1)**d * sum(x**j for j in range(d+1)) for x in X]
              for d in range(r+1)]
    for p in flats:
        i = n - len(p)
        t = code(p)
        if i == 0:
            f = (1,) * len(X)
        else:
            sums = [[0] * len(X) for _ in range(i+1)]
            for pieces in product(*(refinements(block) for block in p)):
                u = sum(pieces)
                if u != t:
                    j, v = F[u]
                    row = sums[i-j]
                    for x in X:
                        row[x] += v[x]
            f = tuple(sum(weight[d][x] * sums[d][x] for d in range(1, i+1))
                      for x in X)
        F[t] = i, f
        for x in X:
            totals[i][x] += f[x]

    # Prop. 4.7: every enumerated flat lies below the one-block partition.
    h = tuple(sum(totals[i][x] * (-x)**(r-i) for i in range(r+1)) for x in X)
    if keep12 and not k:
        assert h[0] == 24 * prod(range(2, a+2)) * prod(range(3, b+3))
    partitions.cache_clear()
    refinements.cache_clear()
    return len(flats), h

@cache
def interpolation(r):
    return sp.Matrix([[x**j * (1+x)**(r-1-2*j) for j in range(4)]
                      for x in range(4)]).inv()

def variations(seq):
    s = [sp.sign(v) for v in seq if v != 0]
    return sum(a != b for a, b in zip(s, s[1:]))

rows = {}
for size in (3, 4):
    r = size + 4
    for a in range(1, size):
        b = size - a
        for keep in (True, False):
            for k in range(4):
                par = (a, b, "kept" if keep else "deleted", k)
                nf, h = evaluate(a, b, keep, k)
                gv = interpolation(r) * sp.Matrix(h[:4])
                assert all(v.is_Integer for v in gv)
                g = tuple(map(int, gv))
                assert h[4] == sum(g[j]*4**j*5**(r-1-2*j) for j in range(4))
                P = sp.Poly.from_list(g[::-1], Z, domain=sp.QQ)
                D = int(P.discriminant())
                chain = P.sqf_part().sturm()
                V = (variations([q.LC()*(-1)**q.degree() for q in chain]),
                     variations([q.eval(0) for q in chain]),
                     variations([q.LC() for q in chain]))
                R = Fraction(D, (g[0]*g[3])**2) if g[0]*g[3] else None
                rows[par] = (nf, h, g, D, V, R)
                print(par, "flats", nf, "gamma", g, "disc", D, "Sturm", V, flush=True)

assert len(rows) == 40
if all(v[5] is not None for v in rows.values()):
    for size in (3, 4):
        keys = [p for p in rows if p[0]+p[1] == size]
        ordered = sorted(keys, key=lambda p: rows[p][5])
        for label, p in (("minimum", ordered[0]), ("maximum", ordered[-1])):
            print("rank", size+4, label, p, "normalized disc", rows[p][5],
                  "H*(0..4)", rows[p][1])
        for a in range(1, size):
            order = [p[2][0]+str(p[3]) for p in ordered if p[0] == a]
            print("increasing normalized disc", (a, size-a), " ".join(order))

        # Look for two rational separators shared by the entire rank.
        zs = sorted({Fraction(-p,q) for p in range(1,13) for q in range(1,41)},
                    key=lambda z: (abs(z.numerator)+z.denominator, z))
        def scaled(p, z):
            g = rows[p][2]
            return sum(c*z.numerator**j*z.denominator**(3-j) for j,c in enumerate(g))
        plus = [z for z in zs if all(scaled(p,z) > 0 for p in keys)]
        minus = [z for z in zs if all(scaled(p,z) < 0 for p in keys)]
        pair = next(((u,v) for u in plus for v in minus if u < v), None)
        if pair:
            u, v = pair
            print("rank", size+4, "separators", u, v, "minimum signed margins",
                  min(scaled(p,u) for p in keys), min(-scaled(p,v) for p in keys))
```
