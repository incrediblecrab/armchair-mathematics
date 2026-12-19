```python
import networkx as nx
from fractions import Fraction
from math import floor, ceil

def complete_seed(n, delta):
    g = nx.empty_graph(n)
    child = 1
    for v in range(n):
        end = min(n, child + (delta if v == 0 else delta - 1))
        g.add_edges_from((v, w) for w in range(child, end))
        child = end
    return g

def compressed(g, delta, t):
    vertices = list(nx.bfs_tree(g, 0))
    index = {v: i for i, v in enumerate(vertices)}
    parent = [-1] * len(g)
    for v, w in nx.bfs_edges(g, 0):
        parent[index[w]] = index[v]
    copies = [1] * len(g)  # children of this cell type per actual parent
    for v in vertices:
        p = index[v]
        slots = delta - g.degree(v)
        if slots:
            for depth in range(1, t + 1):
                parent.append(p)
                copies.append(slots if depth == 1 else delta - 1)
                p = len(parent) - 1

    m = len(parent)
    size, height = [1] * m, [0] * m
    for i in range(1, m):
        size[i] = size[parent[i]] * copies[i]
        height[i] = height[parent[i]] + 1
    root_coeff = [s * h for s, h in zip(size, height)]

    def dx(x):
        sub = x.copy()  # subtree weight of one representative
        for i in range(m - 1, 0, -1):
            sub[parent[i]] += copies[i] * sub[i]
        y = [0] * m
        y[0] = sum(a * z for a, z in zip(root_coeff, x))
        for i in range(1, m):
            y[i] = y[parent[i]] + sub[0] - 2 * sub[i]
        return y

    return size, dx

def bounds(g, delta, t, seed_W):
    size, dx = compressed(g, delta, t)
    n, w, b = len(g), seed_W, delta - 1
    for _ in range(t):
        w = b*b*w + (b*n + 1)**2
        n = b*n + 2
    x = [1] * len(size)
    y = dx(x)
    assert sum(size) == n and sum(s*z for s, z in zip(size, y)) == 2*w
    for k in range(160):  # certificate vector x = D^k 1
        lo = hi = 0
        for i in range(1, len(x)):
            if y[i]*x[lo] < y[lo]*x[i]:
                lo = i
            if y[i]*x[hi] > y[hi]*x[i]:
                hi = i
        if (y[hi]*x[lo] - y[lo]*x[hi])*10**9 < x[hi]*x[lo]:
            return Fraction(y[lo], x[lo]), Fraction(y[hi], x[hi]), k, n
        x, y = y, dx(y)
    raise ArithmeticError("Perron bounds did not reach requested width")

def wiener(g):
    return sum(sum(ds.values()) for _, ds in nx.all_pairs_shortest_path_length(g)) // 2

def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())

def enclosure(lo, hi, scale):
    return (floor(scale*lo), ceil(scale*hi), scale)

rounds = (0, 2, 4, 8)
total = wins = 0
closest = {}
for n in (8, 9, 10):
    trees = list(nx.nonisomorphic_trees(n))
    for delta in (4, 5):
        c = complete_seed(n, delta)
        eligible = [g for g in trees if max(dict(g.degree()).values()) == delta]
        competitors = [g for g in eligible if not nx.is_isomorphic(g, c)]
        assert len(competitors) + 1 == len(eligible)
        wc = wiener(c)
        cb = {t: bounds(c, delta, t, wc) for t in rounds}
        gaps = {t: [] for t in rounds}
        for g in competitors:
            wg = wiener(g)
            for t in rounds:
                lc, uc, kc, N = cb[t]
                lg, ug, kg, Ng = bounds(g, delta, t, wg)
                assert N == Ng
                if ug < lc:
                    scale = 1
                    while Fraction(floor(scale*ug)+1, scale) >= lc:
                        scale *= 10
                    q = Fraction(floor(scale*ug)+1, scale)
                    print("COUNTEREXAMPLE", dict(delta=delta, n=n, t=t, N=N,
                          seed=edges(g), q=str(q), competitor_power=kg,
                          complete_power=kc, U_competitor=str(ug), L_complete=str(lc)))
                    wins += int(t != 0)
                elif not lg > uc:
                    raise ArithmeticError(("unresolved comparison", delta, n, t, edges(g)))
                gap_lo, gap_hi = lg-uc, ug-lc
                gaps[t].append((gap_lo, gap_hi))
                total += int(t != 0)
                rel = gap_lo / uc
                if t not in closest or rel < closest[t][0]:
                    closest[t] = (rel, delta, n, N, edges(g), kg, kc,
                                  enclosure(lc, uc, 10**6), enclosure(lg, ug, 10**6),
                                  enclosure(rel, gap_hi/lc, 10**9))
        # Each pair [a,b] encloses 1000 times the smallest signed spectral gap.
        print("delta,seed_n,noncomplete_count =", delta, n, len(competitors),
              "min_gap_x1000 =", {
                  t: enclosure(min(a for a, b in gaps[t]),
                               min(b for a, b in gaps[t]), 1000)[:2]
                  for t in rounds})
print("lifted comparisons:", total, "strict counterexamples:", wins)
for t in rounds:
    print("closest relative gap at t =", t,
          "(delta,seed_n,N,seed_edges,kT,kC,C_interval,T_interval,relative_gap_interval):",
          closest[t][1:])
```
