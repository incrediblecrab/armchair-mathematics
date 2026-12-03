```python
import networkx as nx

H = (0, 1, 2, 4, 8, 16)
SCALE = 10**8

def complete(n):
    g = nx.Graph()
    for v in range(1, n):
        g.add_edge(0 if v <= 5 else 1 + (v - 6) // 4, v)
    return g

def operator(g, h):
    # One coordinate per nonempty (seed vertex, attached depth) cell.
    idx = {0: 0}
    p, b, labels = [-1], [1], [(0, 0)]
    for u, v in nx.bfs_edges(g, 0):
        idx[v] = len(p)
        p.append(idx[u])
        b.append(1)
        labels.append((v, 0))
    for v, i in idx.items():
        slots = 5 - g.degree(v)
        if slots:
            for j in range(1, h + 1):
                p.append(i)
                b.append(slots if j == 1 else 4)
                labels.append((v, j))
                i = len(p) - 1
    card = [1]
    for i in range(1, len(p)):
        card.append(card[p[i]] * b[i])
    assert sum(card) == 4**h * len(g) + 2 * (4**h - 1) // 3

    def apply(x):
        # s[i] is the subtree weight below ONE representative, including itself.
        s = x.copy()
        for i in range(len(p) - 1, 0, -1):
            s[p[i]] += b[i] * s[i]
        # At the root each edge contributes its descendant-side weight.
        y = [sum(card[i] * s[i] for i in range(1, len(p)))]
        for i in range(1, len(p)):
            y.append(y[p[i]] + s[0] - 2 * s[i])
        return y
    return labels, apply

def literal_check(g, h, baseline):
    labels, apply = operator(g, h)
    t = g.copy()
    cell = {v: (v, 0) for v in g}
    for _ in range(h):
        for v, d in list(t.degree()):
            a, j = cell[v]
            for _ in range(5 - d):
                w = len(t)
                t.add_edge(v, w)
                cell[w] = (a, j + 1)
    if baseline:
        def shape(tree, v, parent):
            return tuple(sorted(shape(tree, w, v) for w in tree[v] if w != parent))
        assert shape(t, 0, None) == shape(complete(len(t)), 0, None)
    index = {label: i for i, label in enumerate(labels)}
    x = [1 + (i*i + 7*i) % 29 for i in range(len(labels))]
    y = apply(x)
    for v, dist in nx.all_pairs_shortest_path_length(t):
        assert y[index[cell[v]]] == sum(d * x[index[cell[w]]] for w, d in dist.items())

def bounds(g, h):
    labels, apply = operator(g, h)
    x = [1] * len(labels)
    for t in range(100):
        y = apply(x)
        q = [SCALE * a // b for a, b in zip(y, x)]
        # Outward rounding: lo/SCALE <= rho < hi/SCALE.
        yield t, min(q), max(q) + 1
        x = y

def parent_code(g):
    idx, parents = {0: 0}, []
    for u, v in nx.bfs_edges(g, 0):
        parents.append(idx[u])
        idx[v] = len(parents)
    return tuple(parents)  # edges (parents[i-1], i), i=1,...,m-1

print("All interval endpoints are integers in units of 1/10^8.")
print("m h n  counts(rival-higher,rival-lower,unresolved)  "
      "C_interval  min_rival_minus_C_interval  tC,max_first_separating_tR  closest_seed")
for m in (11, 12, 13):
    c = complete(m)
    rivals = []
    skipped = 0
    for g in nx.nonisomorphic_trees(m):
        if max(dict(g.degree()).values()) != 5:
            continue
        if nx.is_isomorphic(g, c):
            skipped += 1
        else:
            rivals.append(g)
    assert skipped == 1
    rivals.sort(key=lambda g: sum(sum(d.values()) for _, d in nx.all_pairs_shortest_path_length(g)))
    literal_check(c, 2, True)
    literal_check(rivals[0], 2, False)
    print("m =", m, "noncomplete seed classes =", len(rivals), flush=True)
    for h in H:
        for tc, cl, cu in bounds(c, h):
            if cu - cl <= 2:
                break
        assert cu - cl <= 2
        records = []
        best_u = None
        first_reversal = None
        for g in rivals:
            first = None
            for t, lo, hi in bounds(g, h):
                if first is None and (lo > cu or hi < cl):
                    first = t
                if lo > cu and best_u is not None and lo > best_u:
                    break  # certified higher than both C and the best rival
                if hi - lo <= 2:
                    break
            if hi < cl and first_reversal is None:
                first_reversal = (parent_code(g), t, lo, hi, tc, cl, cu)
            records.append((lo, hi, first, g))
            best_u = hi if best_u is None else min(best_u, hi)
        higher = sum(lo > cu for lo, hi, first, g in records)
        lower = sum(hi < cl for lo, hi, first, g in records)
        unresolved = len(rivals) - higher - lower
        contenders = [parent_code(g) for lo, hi, first, g in records if lo <= best_u]
        print(m, h, 4**h*m + 2*(4**h-1)//3, (higher, lower, unresolved),
              (cl, cu), (min(r[0] for r in records) - cu, best_u - cl),
              (tc, max((r[2] for r in records if r[2] is not None), default=None)),
              contenders, flush=True)
        if first_reversal:
            print("REVERSAL: parent code, tR, LR, UR, tC, LC, UC =", first_reversal)
        if unresolved:
            print("OVERLAP:", [(parent_code(g), lo, hi) for lo, hi, _, g in records
                               if lo <= cu and hi >= cl], flush=True)
```
