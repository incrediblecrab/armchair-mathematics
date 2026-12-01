```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
import sympy as sp

t = sp.Symbol("t")

def cycle_solver(a):
    r = sum(a)
    b = tuple(a[i] + a[(i+1) % 4] for i in range(4))
    cuts = []
    for mask in range(16):
        outside = tuple(i for i in range(4) if not (mask >> i & 1))
        cap = sum(a[i] for i in range(4)
                  if (mask >> i & 1) or (mask >> ((i-1) % 4) & 1))
        cuts.append((outside, cap))

    @cache
    def rank(c):
        return min(cap + sum(c[i] for i in outside) for outside, cap in cuts)

    # In a matching, class i uses at most b_i elements. The index b_i
    # therefore represents a full class of size n_i for every n_i >= b_i.
    flats = []
    for c in product(*(range(v+1) for v in b)):
        k = rank(c)
        if all(c[i] == b[i] or rank(c[:i] + (c[i]+1,) + c[i+1:]) == k+1
               for i in range(4)):
            flats.append((k, c))
    flats.sort(reverse=True)
    assert flats[0] == (r, b) and flats[-1] == (0, (0,)*4)
    rows = []
    for u, (k, c) in enumerate(flats):
        row = []
        for v in range(1, u):  # handle the top term separately
            l, d = flats[v]
            if all(ci <= di for ci, di in zip(c, d)):
                assert l > k
                keys = tuple(ci*(bi+1) + di for ci, di, bi in zip(c, d, b))
                row.append((v, l-k, *keys))
        rows.append(row)

    def solve(n):
        tables = []
        for ni, bi in zip(n, b):
            assert ni >= bi
            tables.append([0 if j < i else 1 if j == bi else comb(ni-i, j-i)
                           for i in range(bi+1) for j in range(bi+1)])
        w0, w1, w2, w3 = tables
        lifted = [None]
        for u in range(1, len(flats)):
            k = flats[u][0]
            m = r-k
            # A(c,top)-C(c,top) = (-1)^(m+1) (1+...+x^(m-1)).
            h = [(-1)**(m+1)] * m
            for v, q, i, j, l, s in rows[u]:
                w = w0[i]*w1[j]*w2[l]*w3[s]
                for e, val in enumerate(lifted[v][q]):
                    h[e] += w*val
            assert h == h[::-1]
            lifted.append([None] + [
                [(-1)**(q+1) * sum(h[max(0, e-q):min(e+1, m)])
                 for e in range(m+q)] for q in range(1, k+1)])
        residual = h[:]
        g = []
        for j in range((r-1)//2+1):
            v = residual[j]
            g.append(v)
            for i in range(r-2*j):
                residual[i+j] -= v*comb(r-1-2*j, i)
        assert not any(residual) and g[0] > 0 and min(g) >= 0
        return tuple(g)
    return b, Counter(k for k, c in flats), solve

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    return (P.degree(), Q.degree(),
            variations((-1)**p.degree()*p.LC() for p in seq),
            variations(p.TC() for p in seq))

def common_separators(records, m):
    # Find shared rational sign witnesses, preferring points far from cancellation.
    grid = sorted({-j*Fraction(2)**e for j in (1, 3, 5, 7) for e in range(-18, 5)})
    runs = []
    for z in grid:
        p, q = z.numerator, z.denominator
        weights = [p**i*q**(m-i) for i in range(m+1)]
        vals = [sum(v*w for v, w in zip(g, weights)) for _, g, _ in records]
        if min(vals) > 0 or max(vals) < 0:
            s = 1 if vals[0] > 0 else -1
            margin = min(Fraction(abs(v), sum(c*abs(w) for c, w in zip(g, weights)))
                         for v, (_, g, _) in zip(vals, records))
            if not runs or runs[-1][0] != s:
                runs.append((s, margin, z))
            elif margin > runs[-1][1]:
                runs[-1] = (s, margin, z)
    return [(str(z), s) for s, _, z in runs[1:-1]]

for a in ((1, 2, 1, 3), (1, 3, 2, 3)):
    b, counts, solve = cycle_solver(a)
    records = []
    for f in product((1, 4, 32), repeat=4):
        n = tuple(v*w for v, w in zip(b, f))
        g = solve(n)
        cert = sturm(g)
        records.append((n, g, cert))
        if cert[2]-cert[3] < cert[1]:
            print("COUNTEREXAMPLE: a,n,G,(degG,degQ,V-inf,V0) =", a,n,g,cert, flush=True)
    print("a =", a, "flat types by rank =", sorted(counts.items()))
    print("Sturm histogram (degG,degQ,V-inf,V0):", dict(Counter(c for _, _, c in records)))
    for i in (0, 20, 80):
        print("n,G,certificate =", records[i])
    print("Common interior sign witnesses:", common_separators(records, (sum(a)-1)//2),
          flush=True)
```
