```python
import itertools as it
import json
import tempfile
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np

work = Path(tempfile.mkdtemp(prefix="sixtrack-", dir="."))
pairs = list(it.permutations(range(4), 2))
pid = {p: i for i, p in enumerate(pairs)}
P = np.array(pairs, dtype=np.uint8)
powers = 12 ** np.arange(4, -1, -1, dtype=np.int32)
raw = np.arange(12**5, dtype=np.int32)
digits = ((raw[:, None] // powers) % 12).astype(np.uint8)
normal = []
for a, b in pairs:
    order = [a, b] + sorted(set(range(4)) - {a, b})
    normal.append([pid[order.index(x), order.index(y)] for x, y in pairs])
normal = np.array(normal, dtype=np.uint8)
swap = [0, 1, 3, 2]
swapped = np.array([pid[swap[x], swap[y]] for x, y in pairs], dtype=np.uint8)
rep = np.minimum(raw, swapped[digits] @ powers)
reps, rank = np.unique(rep, return_inverse=True)
rank = rank.astype(np.int32)
rows = np.column_stack((np.zeros(len(reps), dtype=np.uint8), digits[reps]))
assert len(rows) == 124432

def orbit(d):
    z = normal[d[..., :1], d]
    return rank[z[..., 1:] @ powers]

assert np.array_equal(orbit(rows), np.arange(len(rows)))

def cycle(g, *vs):
    nx.add_cycle(g, vs)

K = nx.Graph([(0, 1)])
for w, (a, b) in enumerate([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4):
    K.add_edges_from([(a, w), (w, b)])
H = K.copy()
cycle(H, 9, 10, 11, 12, 13)
hs = [(i, i + 5) for i in range(4, 9)]
H.add_edges_from(hs)
J = nx.Graph()
for vs in [(0, 1, 2), (5, 8, 9), (3, 6, 4, 7)]:
    cycle(J, *vs)
js = [(0, 3), (1, 4), (2, 5), (6, 8), (7, 9)]
J.add_edges_from(js)

shores = []
for name, base, joins in [('H', H, hs), ('J', J, js)]:
    for cut in it.combinations(range(5), 3):
        g = base.copy()
        g.remove_edges_from(joins[i] for i in cut)
        if nx.is_connected(g):
            shores.append((name + ''.join(map(str, cut)), g))
for name, base, v in [('P+T', nx.cycle_graph(5), 0), ('K02+T', K, 4), ('K23+T', K, 8)]:
    g = base.copy()
    t = len(g)
    cycle(g, t, t+1, t+2)
    g.add_edge(v, t)
    shores.append((name, g))
assert len(shores) == 21

# For a degree-two port, enumerate its legal (inside, outside) pair digits.
opts = {}
for x in range(4):
    for a, b in it.product(range(4), repeat=2):
        if x not in (a, b):
            ds = [pid[x, y] for y in range(4) if y != x and len({a, b, y}) == 2]
            assert len(ds) == 2
            opts[x, a, b] = 12 * ds[0] + ds[1]
lookup = np.array([divmod(i, 12) for i in range(144)], dtype=np.uint8)
bits = np.array(list(it.product((0, 1), repeat=6)), dtype=np.uint8)

def shore_table(g):
    n = len(g)
    adj = [sorted(g[v]) for v in range(n)]
    ports = [v for v in range(n) if len(adj[v]) == 2]
    assert len(ports) == 6 and all(len(s) in (2, 3) for s in adj)
    triples = [set(s) for s in adj if len(s) == 3]
    order, used = [], set()
    while len(order) < n:
        def score(v):
            return (sum(v in s and s - {v} <= used for s in triples),
                    len(used.intersection(adj[v])), len(adj[v]), -v)
        v = max(set(range(n)) - used, key=score)
        order.append(v)
        used.add(v)
    pos = {v: i for i, v in enumerate(order)}
    back = [[u for u in adj[v] if pos[u] < i] for i, v in enumerate(order)]
    checks = [[] for _ in order]
    for s in triples:
        checks[max(pos[v] for v in s)].append(tuple(s))
    col = [-1] * n
    sigs = set()
    def visit(i, hi):
        if i == n:
            sigs.add(tuple(opts[col[v], col[adj[v][0]], col[adj[v][1]]] for v in ports))
            return
        v = order[i]
        for x in range(min(hi + 2, 4)):
            if any(col[u] == x for u in back[i]):
                continue
            col[v] = x
            if all(len({col[a], col[b], col[c]}) == 2 for a, b, c in checks[i]):
                visit(i + 1, max(x, hi))
    visit(0, -1)
    sig = np.array(sorted(sigs), dtype=np.uint8)
    table = np.zeros(len(rows), dtype=bool)
    for start in range(0, len(sig), 256):
        z = lookup[sig[start:start+256]]
        d = z[:, np.arange(6)[None, :], bits]
        table[orbit(d).ravel()] = True
    return ports, table

meta, tables = [], []
for name, g in shores:
    ports, table = shore_table(g)
    meta.append(dict(name=name, ports=ports, edges=sorted(tuple(sorted(e)) for e in g.edges())))
    tables.append(table)
tables = np.array(tables)
assert tables.all(axis=1).sum() == 0 and tables.any(axis=1).all()

def matchings(vs):
    if not vs:
        yield ()
    else:
        for j in vs[1:]:
            for m in matchings([k for k in vs[1:] if k != j]):
                yield ((vs[0], j),) + m

ms = list(matchings(list(range(6))))
assert len(ms) == 15
inside, outside = P[rows][..., 0], P[rows][..., 1]
def cylinders(a):
    return np.array([np.logical_and.reduce([a[:, i] != a[:, j] for i, j in m]) for m in ms])
C, Crev = cylinders(inside), cylinders(outside)
# A permutation transports a perfect matching to another perfect matching.
# Thus these counts cover all 720 right orders, with the original right pairs reversed.
hits = np.array([[np.count_nonzero(t & c) for c in Crev] for t in tables])
contains = np.array([[not np.any(c & ~t) for c in C] for t in tables])
print("shore : table size, min/max reversed cylinder intersection, contained cylinders")
for s, t, h, k in zip(meta, tables, hits, contains):
    print(s['name'], int(t.sum()), int(h.min()), int(h.max()), int(k.sum()))
print("cylinder sizes:", sorted(set(map(int, C.sum(axis=1)))))
print("zero intersections:", int((hits == 0).sum()), "of", hits.size,
      "representing", hits.size * 720, "ordered tests")

# Check all local predecessor obligations of a matching, including i matched to j.
predstats = Counter()
for b, d in pairs:
    for x, y in it.product(range(4), repeat=2):
        if b == x or d == y:
            continue
        pred = [(a, c) for a, c in it.product(range(4), repeat=2)
                if a != b and c != d and len({a, d, x}) == len({c, b, y}) == 2]
        assert len(pred) == 4 and any(a != c for a, c in pred)
        for u, v in it.product(range(4), repeat=2):
            assert any(a != u and c != v for a, c in pred)
        predstats[len(pred), sum(a != c for a, c in pred)] += 1
print("local cases (predecessors, predecessors with old ij unequal):", dict(predstats))
np.savez_compressed(work/'base.npz', rows=rows, rank=rank, normal=normal, powers=powers,
                    tables=tables, C=C, hits=hits)
(work/'shores.json').write_text(json.dumps(meta))
print("workspace:", work.resolve(), flush=True)
```
