```python
from collections import Counter
from itertools import combinations
from math import comb
import sympy as sp

bottom, point, top = (0,), (1,), (5,)

def wing(q, k, central):
    c = (0, 0, 1)
    dirs = [(1, t) for t in range(q)] + [(0, 1)]
    plane = [(u, v, w) for u, v in dirs for w in range(q)] + [c]
    p = c if central else (1, 0, 0)
    Y = [s for s in plane if (s == c or s[:2] in dirs[:k]) and s != p]
    n = len(Y)
    assert n == q*k
    lines = []
    for a, b, d in plane:
        L = sum(1 << i for i, (u, v, w) in enumerate(Y)
                if (a*u + b*v + d*w) % q == 0)
        if L.bit_count() >= 2:
            through = (a*p[0] + b*p[1] + d*p[2]) % q == 0
            lines.append((L, through))

    # A bad pair lies on a line through p with at least four original points.
    rays = [L for L, through in lines if through and L.bit_count() >= 3]
    mult = Counter({bottom: 1, point: n, top: 1})
    def add(key, count):
        assert count >= 0, (q, k, central, key, count)
        if count:
            mult[key] += count

    bad = sum(comb(R.bit_count(), 2) for R in rays)
    add((2, 1), bad)
    add((2, 0), comb(n, 2) - bad)
    triangles = comb(n, 3)
    arcs = comb(n, 4)
    for L, through in lines:
        m = L.bit_count()
        triangles -= comb(m, 3)
        arcs -= comb(m, 4) + comb(m, 3)*(n-m)
        if m < 3:
            continue
        add((3, 'L', through, m), 1)
        # For a line not through p, the extra point can form at most one
        # bad pair with a point of the line.
        matched = 0 if through else sum(R.bit_count()-1 for R in rays if R & L)
        add((4, 'L', through, m, 0), n-m-matched)
        add((4, 'L', through, m, 1), matched)

    tri1 = sum(comb(R.bit_count(), 2)*(n-R.bit_count()) for R in rays)
    add((3, 'T', 1), tri1)
    add((3, 'T', 0), triangles-tri1)

    # Count (bad edge, four-arc) incidences. Once the edge on R is fixed,
    # exclude off-ray pairs collinear with either endpoint.
    incid = 0
    for R in rays:
        m = R.bit_count()
        excluded = sum(comb(L.bit_count()-1, 2)
                       for L, through in lines if not through and L & R)
        incid += comb(m, 2)*comb(n-m, 2) - (m-1)*excluded
    arc2 = sum(comb(R.bit_count(), 2)*comb(S.bit_count(), 2)
               for R, S in combinations(rays, 2))
    add((4, 'Q', 2), arc2)
    add((4, 'Q', 1), incid-2*arc2)
    add((4, 'Q', 0), arcs-incid+arc2)

    # Weak lower-flat multiplicities per individual upper flat of each type.
    down = {}
    for F in mult:
        r = F[0]
        if F == top:
            down[F] = dict(mult)
            continue
        D = {bottom: 1, F: 1}
        if r == 2:
            D[point] = 2
        if r >= 3:
            if F[1] == 'T':
                size, edges = 3, F[2]
            elif F[1] == 'Q':
                b = F[2]
                size, edges = 4, b
                D[3, 'T', 1], D[3, 'T', 0] = 2*b, 4-2*b
            else:
                through, m = F[2:4]
                size = m + (r == 4)
                edges = comb(m, 2) if through else 0
                if r == 4:
                    cross = F[4]
                    edges += cross
                    t1 = comb(m, 2) if through else cross*(m-1)
                    D[3, 'L', through, m] = 1
                    D[3, 'T', 1], D[3, 'T', 0] = t1, comb(m, 2)-t1
            D[point] = size
            D[2, 1], D[2, 0] = edges, comb(size, 2)-edges
        assert all(v >= 0 and (not v or t in mult) for t, v in D.items())
        down[F] = {t: v for t, v in D.items() if v}
    return down

def state(F):
    # 2: spans p; 1: does not span p but F+p is closed; 0: neither.
    r = F[0]
    if F == top or (r in (3, 4) and F[1] == 'L' and F[2]):
        return 2
    if r == 4 or (r == 2 and F[1]) or (F[:2] == (3, 'T') and F[2]):
        return 0
    return 1

def sum_lattice(U, V):
    pairs = []
    for a in U:
        for b in V:
            sa, sb = state(a), state(b)
            if (sa, sb) not in ((0, 2), (2, 0)):
                pairs.append((a[0]+b[0]-(sa == sb == 2), a, b))
    pairs.sort(key=lambda t: t[0])
    idx = {(a, b): i for i, (_, a, b) in enumerate(pairs)}
    ranks = [r for r, _, _ in pairs]
    down = []
    for j, (r, a, b) in enumerate(pairs):
        row = []
        for u, m in U[a].items():
            for v, n in V[b].items():
                i = idx.get((u, v))
                if i is not None and i != j:
                    assert ranks[i] < r
                    row.append((i, m*n))
        down.append(row)
    assert ranks[0] == 0 and ranks[-1] == 9
    return ranks, down

def gamma(ranks, down):
    # Pack the 256 flag counts into integer lanes. Each individual count
    # is bounded by the number of ordered nine-tuples of ground elements.
    w = 9*sum(m for i, m in down[-1] if ranks[i] == 1).bit_length()+1
    flags = [1]
    for r, row in zip(ranks[1:], down[1:]):
        z = sum(m*flags[i] for i, m in row)
        flags.append(z if r == 9 else z << (w*(1 << (r-1))))
    h = [(flags[-1] >> (w*i)) & ((1 << w)-1) for i in range(256)]
    assert h[0] == 1
    for bit in (1 << j for j in range(8)):
        for mask in range(256):
            if bit & mask:
                h[mask] -= h[mask ^ bit]
    assert min(h) >= 0
    g = [0]*5
    for s in range(128):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[255 ^ s]
    return tuple(g)

def direct_H(ranks, down, x):
    # Solve A H*=Z from the top, summing equations over each lower type.
    N = dict(down[-1])
    N[len(ranks)-1] = 1
    h = [N[i]*(-x)**(9-r) for i, r in enumerate(ranks)]
    A = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(10)]
    for j in reversed(range(len(ranks))):
        for i, m in down[j]:
            h[i] -= m*A[ranks[j]-ranks[i]]*h[j]
    return h[0]

params = [(q, k) for q in (3, 5, 7, 11) for k in (2, 3, q+1)]
U = {t: wing(*t, True) for t in params}
V = {t: wing(*t, False) for t in params}
y = sp.Symbol('y')
hist, results, sturm = Counter(), {}, {}
for a in params:
    for b in params:
        ranks, down = sum_lattice(U[a], V[b])
        g = gamma(ranks, down)
        results[a, b] = g
        if g not in sturm:
            P = sp.Poly.from_list(list(reversed(g)), gens=y, domain=sp.ZZ)
            Q = P.sqf_part()
            sturm[g] = (P.degree(), Q.degree(), int(Q.count_roots(-sp.oo, 0)))
        deg, sqdeg, neg = sturm[g]
        hist[deg, sqdeg, neg] += 1
        assert g[0] > 0
        if neg != sqdeg or (a, b) == (params[0], params[0]):
            values = [direct_H(ranks, down, x) for x in range(9)]
            check = [sum(v*x**i*(1+x)**(8-2*i) for i, v in enumerate(g))
                     for x in range(9)]
            assert values == check, (a, b, values, check)
            print("AH*=Z", a, b, "H*(0..8)", values, "gamma", g,
                  "degree/squarefree/negative", (deg, sqdeg, neg), flush=True)

print("ordered pairs", len(results), "distinct quartics", len(sturm),
      "degree/squarefree/negative histogram", dict(hist))
for a, b in [((3, 2), (11, 12)), ((11, 12), (3, 2)),
             ((11, 2), (11, 3)), ((11, 3), (11, 2)), ((11, 12), (11, 12))]:
    print("gamma", a, b, results[a, b])
for d in (128, 64, 32, 16, 8, 4, 2, 1):
    vals = [sum(c*(-1)**i*d**(4-i) for i, c in enumerate(g)) for g in results.values()]
    print("y=-1/%d: range of d^4 G(y)" % d, min(vals), max(vals))
```
