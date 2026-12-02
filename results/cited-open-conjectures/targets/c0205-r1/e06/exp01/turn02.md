```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
import hashlib
import networkx as nx
import numpy as np

# Independent audit: generate trees from the graph atlas, and visit all
# tripartitions directly. Use only individual row/column capacities first,
# not the exact bipartite flow test from turn 1.
def forest_reps():
    types = []
    for t in nx.graph_atlas_g():
        if not len(t) or not nx.is_tree(t):
            continue
        if t.number_of_edges() + sum(d == 1 for _, d in t.degree()) > 8:
            continue
        r = min(t)
        c = {v: d % 2 for v, d in nx.single_source_shortest_path_length(t, r).items()}
        swaps = any(c[p[r]] for p in nx.isomorphism.GraphMatcher(t, t).isomorphisms_iter())
        for flip in range(1 if swaps else 2):
            h = t.copy()
            nx.set_node_attributes(h, {v: b ^ flip for v, b in c.items()}, "side")
            types.append(h)
    for ts in combinations_with_replacement(types, 3):
        if sum(map(len, ts)) != 14:
            continue
        g = nx.disjoint_union_all(ts)
        xs = [v for v in g if g.nodes[v]["side"] == 0]
        if len(xs) != 7:
            continue
        ys = sorted(set(g) - set(xs))
        yield nx.relabel_nodes(g, {v: i for i, v in enumerate(xs + ys)})

F = (1 << 14) - 1
grid = np.arange(F + 1)
left, right = [], []
for sep in combinations(range(14), 3):
    s = sum(1 << v for v in sep)
    r = grid[((grid & s) == 0) & (grid != 0) & (grid != (F ^ s))]
    left.append(F ^ s ^ r)
    right.append(r)
L, R = np.concatenate(left), np.concatenate(right)
assert len(L) == 364 * 2046
P = np.array([i.bit_count() for i in range(128)])
lx, rx, ly, ry = L & 127, R & 127, L >> 7, R >> 7

# Internal X matrix and transposed internal Y matrix each have row sums
# 3 (matched) or 4 (unmatched). A row of A has at most 6-|B| slots.
# At least |A|-3 rows in A must be matched even if all slots are present.
def need(a, b):
    return np.where((P[a] > 0) & (P[b] > 3), 9,
                    np.where(P[b] == 3, P[a], np.maximum(P[a]-3, 0)))

keep = (rx != 0) & (ly != 0) & (need(lx, rx) + need(ry, ly) <= 4)
lx, rx, ly, ry = (a[keep] for a in (lx, rx, ly, ry))
rsize = P[rx] + P[ry]
xc = np.array([sum(m << (7*y) for y in range(7)) for m in range(128)])
yc = np.array([sum(127 << (7*y) for y in range(7) if m >> y & 1) for m in range(128)])
rect = xc[rx] & yc[ly]

def col_bound(ds):
    # For every column j in B, 5-d_j <= 6-|A|.
    return np.array([min((1+d for j, d in enumerate(ds) if b >> j & 1),
                         default=7) for b in range(128)])

def simultaneous_budgets(g, sizes):
    def visit(v, parent):
        paid = sum(visit(w, v) for w in g[v] if w != parent)
        cap = 8 - (g.degree(v) == 1)
        if parent is None:
            return paid <= cap
        e = (max(v, parent), min(v, parent))
        local = [r-1 if v >= 7 else 10-r for r in sizes[e]]
        return min((9-c for c in local if paid+c <= cap), default=1000)
    return all(visit(min(cc), None) for cc in nx.connected_components(g))

stages, histogram, partitions = Counter(), Counter(), Counter()
cert = hashlib.sha256()
for g in forest_reps():
    edges = sorted((max(a,b), min(a,b)) for a,b in g.edges())
    bits = {e: 1 << (7*(e[0]-7) + e[1]) for e in edges}
    assert len(edges) == 11
    cross = rect & sum(bits.values())
    ok = ((cross != 0) & ((cross & (cross-1)) == 0) &
          (P[lx] <= col_bound([g.degree(x) for x in range(7)])[rx]) &
          (P[ry] <= col_bound([g.degree(y) for y in range(7,14)])[ly]))
    ce, rs = cross[ok], rsize[ok]
    sizes = {e: tuple(map(int, np.unique(rs[ce == bit]))) for e, bit in bits.items()}
    narrowed = {}
    for y, x in edges:
        t = g.copy()
        t.remove_edge(y, x)
        a = nx.node_connected_component(t, y)
        b = nx.node_connected_component(t, x)
        def weight(vs):
            return len(vs) + sum(g.degree(v) == 1 for v in vs)
        narrowed[y,x] = tuple(r for r in sizes[y,x] if 1+weight(b) <= r <= 10-weight(a))
    raw = sum(map(bool, sizes.values()))
    bounded = sum(map(bool, narrowed.values()))
    histogram[raw, bounded] += 1
    if raw < 11:
        why = "missing sole-crossing cut before branch bounds"
    elif bounded < 11:
        why = "missing sole-crossing cut after branch bounds"
    elif not simultaneous_budgets(g, sizes):
        why = "incompatible charge budgets"
    else:
        why = "needs stronger test"
    stages[why] += 1
    partitions[tuple(sorted(map(len, nx.connected_components(g)))), why] += 1
    cert.update(repr((edges, list(sizes.items()), list(narrowed.items()), why)).encode()+b"\n")

print("Ordered tripartitions:", len(L), "; after interface/row filter:", len(rect))
print("Independent forest count:", sum(stages.values()))
print("Vertexwise relaxation:", sorted(stages.items()))
print("Histogram (arcs with a cut before/after branch bounds, forests):", sorted(histogram.items()))
print("By component orders:", sorted(partitions.items()))
print("Audit manifest SHA256:", cert.hexdigest())
```
