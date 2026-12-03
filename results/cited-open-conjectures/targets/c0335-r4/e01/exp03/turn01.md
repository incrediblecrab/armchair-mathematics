```python
from fractions import Fraction as F
import networkx as nx
import numpy as np

heights = (0, 1, 2, 4, 8, 16)  # 0 is the unexpanded control

def core_data(g):
    vertices = sorted(g)
    d = dict(nx.all_pairs_shortest_path_length(g))
    D = np.array([[d[u][v] for v in vertices] for u in vertices], dtype=np.int64)
    leaves = np.array([g.degree(u) == 1 for u in vertices])
    assert all(g.degree(u) in (1, 3) for u in vertices)
    return D, leaves

def quotient(data, h):
    D, leaves = data
    cells = [(i, s) for i in range(len(D))
             for s in range((h if leaves[i] else 0) + 1)]
    a, s = np.array(cells, dtype=np.int64).T
    t = s[None, :]
    w = 1 << s
    near = np.minimum(s[:, None], t)
    Q = (D[np.ix_(a, a)] + s[:, None] + t) * w[None, :]
    Q -= (a[:, None] == a[None, :]) * 2 * (w[None, :] - (1 << (t - near)))
    n = len(D) + int(leaves.sum()) * ((1 << (h + 1)) - 2)
    assert w.sum() == n and Q.min() >= 0
    assert np.array_equal(w[:, None] * Q, (w[:, None] * Q).T)
    return Q.astype(object), n  # arbitrary-precision Python integers for powers

def bounds(Q, k):
    x = np.ones(len(Q), dtype=object)
    for _ in range(k):
        x = Q @ x
    y = Q @ x
    ratios = [F(v, u) for v, u in zip(y, x)]
    return min(ratios), max(ratios)

def ceil(x):
    return -((-x.numerator) // x.denominator)

def grid(interval, scale):
    lo, hi = interval
    return (lo * scale // 1, ceil(hi * scale))

def separator(upper, lower):
    if upper >= lower:
        return None
    scale = 1
    while True:
        r = F(upper * scale // 1 + 1, scale)
        if r < lower:
            return str(r)
        scale *= 10

records = []
all_trends = []
for m in range(12, 21, 2):
    k = (m - 2) // 2
    # Removing all leaves leaves a subcubic tree on k vertices.
    # Its unique inverse adds 3-deg(v) leaves at each skeleton vertex.
    candidates = []
    total = 0
    for sk in nx.nonisomorphic_trees(k):
        if max(dict(sk.degree()).values()) > 3:
            continue
        total += 1
        g = sk.copy()
        for v in sorted(sk):
            for _ in range(3 - sk.degree(v)):
                g.add_edge(v, len(g))
        D, leaf = core_data(g)
        assert len(g) == m
        if any(max(row[leaf]) - min(row[leaf]) <= 1 for row in D[~leaf]):
            continue
        edges = tuple(sorted(tuple(sorted(e)) for e in sk.edges()))
        candidates.append((edges, (D, leaf)))

    C = nx.Graph()
    C.add_edges_from((0 if j <= 3 else (j - 2) // 2, j) for j in range(1, m))
    cd = core_data(C)
    series = {edges: [] for edges, _ in candidates}
    cuts, norm_gaps, signs = [], [], []
    for h in heights:
        QC, n = quotient(cd, h)
        cb = bounds(QC, 32)
        trials = []
        for edges, data in candidates:
            Q, ns = quotient(data, h)
            assert ns == n
            tb = bounds(Q, 32)
            local_cb = cb
            if not (tb[0] > cb[1] or tb[1] < cb[0]):
                tb, local_cb = bounds(Q, 96), bounds(QC, 96)
            cl, cu = local_cb
            tl, tu = tb
            gap = (tl - cu, tu - cl)
            rel = (tl/cu - 1, tu/cl - 1)
            ng = (gap[0]/n, gap[1]/n)
            series[edges].append((gap, rel, ng))
            trials.append(tb)
            records.append((m, h, n, edges, gap, rel, ng))
            if tu < cl:
                print("COUNTEREXAMPLE: m,h,n,skeleton =", m, h, n, edges,
                      "T upper =", tu, "C lower =", cl, flush=True)
            elif tl <= cu:
                print("UNRESOLVED:", m, h, edges, grid(gap, 10**9), flush=True)
        if trials:
            cuts.append(separator(cb[1], min(t[0] for t in trials)))
            norm_gaps.append(grid(((min(t[0] for t in trials)-cb[1])/n,
                                   (min(t[1] for t in trials)-cb[0])/n), 10**6))
            signs.append((sum(t[0] > cb[1] for t in trials),
                          sum(t[1] < cb[0] for t in trials)))
    all_trends.extend(series.values())
    print("m,total,eligible =", m, total, len(candidates),
          "\nh =", heights, "\n(T>C,T<C) =", signs,
          "\nstrict separators C<r<every T =", cuts,
          "\nmin gap/n in millionths, outward =", norm_gaps, flush=True)

for h in heights:
    subset = [r for r in records if r[1] == h]
    if not subset:
        continue
    for idx, label in ((4, "absolute gap"), (5, "relative gap")):
        best = min(subset, key=lambda r: r[idx][1])
        unique = all(best[idx][1] < r[idx][0] for r in subset if r is not best)
        interval = (min(r[idx][0] for r in subset), best[idx][1])
        print("h =", h, "min", label, "in millionths =", grid(interval, 10**6),
              "m =", best[0], "skeleton =", best[3], "unique =", unique)

for j, label in enumerate(("absolute gap", "relative gap", "gap/n")):
    inc = sum(all(a[j][1] < b[j][0] for a, b in zip(s[1:], s[2:])) for s in all_trends)
    dec = sum(all(a[j][0] > b[j][1] for a, b in zip(s[1:], s[2:])) for s in all_trends)
    print(label, "strictly increasing/decreasing across positive heights:",
          inc, dec, "out of", len(all_trends))
```
