```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

# Vertex 3*i+t has type (A1,A2,A3,B1,B2,B3,Z)[i] and index t.
V = range(21)
cuts = [s for k in range(3) for s in combinations(V, k)]
assert len(cuts) == 232
live = [sum(1 << j for j, s in enumerate(cuts) if v not in s) for v in V]
roots = [0] * 21
for j, s in enumerate(cuts):
    roots[next(v for v in V if v not in s)] |= 1 << j

heavy_types = [(6, 0), (3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 6)]
pairs = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]

def graph(p):
    # Shift order: A12,A13,A23,B12,B13,B23,B3->Z,A1->Z,Z->B3.
    rules = [(i, j, p[6] if (i, j) == (5, 6) else 0) for i, j in heavy_types]
    reps = [(3*i, 3*j+d) for i, j, d in rules]
    for (i, j), d in zip(pairs, p):
        rules.extend([(i, j, d), (j, i, -d)])
    for i in range(3):
        rules.extend([(i, 6, p[7] if i == 0 else 0),
                      (6, 3+i, p[8] if i == 2 else 0)])
    out, inc = [[] for _ in V], [[] for _ in V]
    for i, j, d in rules:
        for t in range(3):
            u, v = 3*i+t, 3*j+(t+d)%3
            out[u].append(v)
            inc[v].append(u)
    assert all(len(set(out[v])) == len(out[v]) == (3 if v < 9 else 4)
               and len(set(inc[v])) == len(inc[v]) == (3 if 9 <= v < 18 else 4)
               and v not in out[v] for v in V)
    return out, inc, reps

def pad(row):
    assert len(row) in (3, 4)
    return tuple(row) if len(row) == 4 else (*row, row[0])

# Bit j of r[v] records reachability of v in deletion scenario cuts[j].
def reach(pred, seed, target=None, demand=0):
    r = seed
    while True:
        q = [m & (x | r[a] | r[b] | r[c] | r[d])
             for m, x, (a, b, c, d) in zip(live, r, pred)]
        if q == r or (target is not None and q[target] & demand == demand):
            return q
        r = q

hist, patterns, strata = Counter(), Counter(), Counter()
best = -1
example = None
for p in product(range(3), repeat=9):
    out, inc, reps = graph(p)
    pred = list(map(pad, inc))
    zeros = sum((p[i]+p[i+2]-p[i+1]) % 3 == 0 for i in (0, 3))
    if reach(pred, roots) != live or reach(list(map(pad, out)), roots) != live:
        strata[zeros, -1] += 1
        continue
    mask, witnesses = 0, []
    for h, (u, v) in enumerate(reps):
        # If both endpoints survive, D-e-S is strong iff u can still reach v.
        demand = live[u] & live[v]
        seed = [0] * 21
        seed[u] = demand
        old = pred[v]
        pred[v] = pad([w for w in inc[v] if w != u])
        missing = demand & ~reach(pred, seed, v, demand)[v]
        pred[v] = old
        if missing:
            mask |= 1 << h
            witnesses.append(cuts[(missing & -missing).bit_length()-1])
        else:
            witnesses.append(None)
    n = mask.bit_count()
    hist[n] += 1
    patterns[mask] += 1
    strata[zeros, n] += 1
    if n > best:
        best, example = n, (p, witnesses)

assert sum(strata.values()) == 3**9
print("total, strong, nonstrong:", 3**9, sum(hist.values()), 3**9-sum(hist.values()))
print("critical heavy types 0..7:", [hist[i] for i in range(8)])
print("critical counts by type (hypothesis order):",
      [sum(c for m, c in patterns.items() if m & (1 << h)) for h in range(7)])
for z in range(3):
    print("zero triangle sums:", z, "nonstrong:", strata[z, -1],
          "strong histogram 0..7:", [strata[z, i] for i in range(8)])
print("critical masks (bit 0 = Z->A1):", sorted(patterns.items()))

if example is not None:
    p, witnesses = example
    out, _, reps = graph(p)
    G = nx.DiGraph((u, v) for u in V for v in out[u])
    checks = sum(nx.is_strongly_connected(G.subgraph(set(V)-set(s))) for s in cuts)
    assert checks == 232
    print("best tuple:", p, "strong deletion checks:", checks, "arcs:", G.number_of_edges())
    for (u, v), s in zip(reps, witnesses):
        H = G.copy()
        H.remove_edge(u, v)
        if s is not None:
            H.remove_nodes_from(s)
            X = {u} | nx.descendants(H, u)
            assert v not in X
            assert [(a, b) for a, b in G.edges
                    if a in X and b not in X and b not in s] == [(u, v)]
            print((u, v), "separator:", s, "reachable side:", sorted(X))
        else:
            paths = list(nx.node_disjoint_paths(H, u, v))[:3]
            assert len(paths) == 3
            mids = [w for path in paths for w in path[1:-1]]
            assert len(mids) == len(set(mids))
            print((u, v), "removable; replacement paths:", paths)
```
