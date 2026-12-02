```python
from fractions import Fraction
from itertools import islice
import networkx as nx
from networkx.algorithms.isomorphism import tree_isomorphism

A000055 = (1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
           7741, 19320, 48629, 123867, 317955, 823065)  # n = 2,...,20

def parents(G):
    order = [next(iter(G))]
    seen = set(order)
    p = bytearray([0])
    for i, u in enumerate(order):
        for v in G[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                p.append(i)
    return bytes(p)

def complete(n, d):
    p = [0]
    for u in range(n):
        p.extend([u] * min(n - len(p), d - (u != 0)))
    assert len(p) == n
    return bytes(p)

def edges(p):
    return [(p[v], v) for v in range(1, len(p))]

def graph(p):
    G = nx.Graph()
    G.add_edges_from(edges(p))
    return G

def degree_and_cut(p):
    n = len(p)
    size = [1] * n
    deg = [0] + [1] * (n - 1)
    w = 0
    for v in range(n - 1, 0, -1):
        u, s = p[v], size[v]
        deg[u] += 1
        size[u] += s
        w += s * (n - s)
    return max(deg), 2 * w

def multiply(p, x):
    # At the root, each edge contributes its descendant weight.
    # Crossing an edge toward its child subtracts that weight and adds its complement.
    n = len(p)
    s = x.copy()
    for v in range(n - 1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])] + [0] * (n - 1)
    for v in range(1, n):
        y[v] = y[p[v]] + s[0] - 2 * s[v]
    return y

def bounds(p):
    x = [1] * len(p)
    while True:
        y = multiply(p, x)
        ratios = [Fraction(a, b) for a, b in zip(y, x)]
        yield min(ratios), max(ratios)
        x = y

def polynomial_compare(t, c):
    import sympy as sp
    z = sp.Symbol("z")
    def poly(p):
        dist = dict(nx.all_pairs_shortest_path_length(graph(p)))
        D = sp.Matrix(len(p), len(p), lambda i, j: dist[i][j])
        return sp.Poly(D.charpoly(z).as_expr(), z)
    pt, pc = poly(t), poly(c)
    rt, rc = [p.real_roots(radicals=False)[-1] for p in (pt, pc)]
    if rt == rc:
        return 0, (pt.all_coeffs(), pc.all_coeffs(), str(rt)), Fraction(0)
    digits = 4
    while True:
        eps = sp.Rational(1, 10**digits)
        (lt, ut), (lc, uc) = [p.intervals(eps=eps)[-1][0] for p in (pt, pc)]
        if ut < lc or uc < lt:
            return (1 if uc < lt else -1), ((lt, ut), (lc, uc)), Fraction(lt - uc)
        digits *= 2

def run():
    totals = [0] * 6
    hardest = None
    global_margin = None
    print("n trees complete cut_wins power_wins polynomial_wins ties "
          "max_rival_k floor(10^9 * certified_strict_gap_lower_bound)", flush=True)
    for n, expected in enumerate(A000055, 2):
        trees = [parents(G) for G in nx.nonisomorphic_trees(n)]
        assert len(trees) == expected and all(len(p) == n for p in trees), n
        degrees = [1] if n == 2 else range(2, n)
        ref = {}
        for d in degrees:
            c = complete(n, d)
            dc, mc = degree_and_cut(c)
            assert dc == d and mc == sum(multiply(c, [1] * n))
            cb = list(islice(bounds(c), 41))
            ref[d] = c, graph(c), mc, cb, (n * cb[12][1]) // 1

        hits = dict.fromkeys(degrees, 0)
        least_cut = {}
        margins = []
        cut = power = polywins = ties = 0
        maxk = -1
        for t in trees:
            d, m = degree_and_cut(t)
            c, gc, mc, cb, threshold = ref[d]
            if m > threshold:  # exactly m/n > U_12(C)
                cut += 1
                if d not in least_cut or m < least_cut[d]:
                    least_cut[d] = m
                continue
            if m == mc and tree_isomorphism(graph(t), gc):
                hits[d] += 1
                continue

            for k, (lt, ut) in enumerate(islice(bounds(t), 41)):
                lc, uc = cb[max(12, k)]
                if ut < lc:
                    print("REVERSAL", "n,d =", (n, d), "T =", edges(t),
                          "C =", edges(c), "kT,kC =", (k, max(12, k)),
                          "U(T) =", ut, "< L(C) =", lc, flush=True)
                    return
                if lt > uc:
                    power += 1
                    margins.append(lt - uc)
                    maxk = max(maxk, k)
                    if hardest is None or (k, n) > hardest[:2]:
                        hardest = (k, n, d, t, c, uc, lt)
                    break
            else:
                sign, cert, margin = polynomial_compare(t, c)
                if sign < 0:
                    print("REVERSAL", n, d, "T =", edges(t), "C =", edges(c),
                          "isolating intervals (T,C) =", cert, flush=True)
                    return
                if sign == 0:
                    ties += 1
                    print("NONISOMORPHIC TIE", n, d, edges(t), edges(c), cert, flush=True)
                else:
                    polywins += 1
                    margins.append(margin)

        assert all(v == 1 for v in hits.values()), (n, hits)
        row = [len(trees), sum(hits.values()), cut, power, polywins, ties]
        assert row[0] == sum(row[1:]), (n, row)
        totals = [a + b for a, b in zip(totals, row)]
        margins.extend(Fraction(m, n) - ref[d][3][12][1] for d, m in least_cut.items())
        margin = min(margins, default=None)
        if margin is not None:
            assert margin > 0
            global_margin = margin if global_margin is None else min(global_margin, margin)
        print(n, *row, maxk, "-" if margin is None else (10**9 * margin) // 1, flush=True)
        del trees

    print("TOTAL trees, complete, cut, power, polynomial, ties:", *totals)
    print("GLOBAL certified lower bound on every strict gap:", global_margin)
    if hardest is not None:
        k, n, d, t, c, uc, lt = hardest
        print("Example requiring the most rival iterations: n,d,kT,kC =", (n, d, k, max(12, k)))
        print("T =", edges(t), "C =", edges(c))
        print("U(C) =", uc, "< L(T) =", lt)

run()
```
