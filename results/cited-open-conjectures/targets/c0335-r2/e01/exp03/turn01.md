```python
from itertools import product
import networkx as nx
import numpy as np

HEIGHTS = (1, 2, 4, 8, 16)
SCALE = 10**9

def seeds(s):
    # Deleting all leaves gives a tree on s-2 vertices of degree at most 3.
    # Its unique inverse attaches 3-deg(v) leaves to each vertex.
    for core in nx.nonisomorphic_trees(s - 2):
        if max(dict(core.degree()).values()) > 3:
            continue
        g = core.copy()
        for v, deg in core.degree():
            for _ in range(3 - deg):
                g.add_edge(v, len(g))
        yield g

def packed(s):
    g = nx.Graph()
    for v in range(1, 2*s - 2):
        g.add_edge(0 if v <= 3 else (v - 2)//2, v)
    return g

def seed_data(g):
    vertices = sorted(g)
    leaves = [v for v in vertices if g.degree(v) == 1]
    internal = [v for v in vertices if g.degree(v) == 3]
    assert vertices == list(range(len(g))) and len(internal) == len(leaves) - 2
    dist = np.array([[row[v] for v in vertices] for row in
                     (nx.single_source_shortest_path_length(g, u) for u in vertices)],
                    dtype=np.int64)
    return internal, leaves, dist

def quotient(data, t):
    internal, leaves, dist = data
    cells = [(v, 0) for v in internal] + list(product(leaves, range(t+1)))
    a, d = np.array(cells, dtype=np.int64).T
    e = d[None, :]
    w = 1 << d
    common = np.minimum(d[:, None], e)
    same = a[:, None] == a[None, :]
    q = (dist[np.ix_(a, a)] + d[:, None] + e) * w
    q -= 2 * same * (w - (1 << (e - common)))
    n = len(leaves) * (1 << (t+1)) - 2
    assert int(w.sum()) == n and q.min() >= 0
    assert np.array_equal(w[:, None]*q, (w[:, None]*q).T)
    return q.astype(object), n

def enclosure(data, t, digits=SCALE):
    # Output [L,U] with L <= digits*rho/n <= U, using Python integers only.
    q, n = quotient(data, t)
    x = np.ones(len(q), dtype=object)
    for k in range(129):
        y = q @ x
        if k % 4 == 0:
            den = n*x
            lo = int(np.min((digits*y)//den))
            hi = int(np.max((digits*y + den - 1)//den))
            if hi-lo <= 4:
                return lo, hi, k
        x = y
    raise ArithmeticError("power bounds did not converge")

records = []
for s in range(8, 13):
    all_seeds = list(seeds(s))
    cdata = seed_data(packed(s))
    reference = {t: enclosure(cdata, t) for t in HEIGHTS}
    count = 0
    group = {t: [] for t in HEIGHTS}
    for g in all_seeds:
        data = seed_data(g)
        leaf_dist = data[2][:, data[1]]
        if np.any(leaf_dist.max(axis=1) - leaf_dist.min(axis=1) <= 1):
            continue
        count += 1
        edges = sorted(tuple(sorted(edge)) for edge in g.edges())
        for t in HEIGHTS:
            lo, hi, k = enclosure(data, t)
            cl, cu, ck = reference[t]
            gl, gu = lo - cu, hi - cl
            group[t].append((gl, gu))
            rec = (gl, gu, s, t, edges, (lo, hi, k), (cl, cu, ck))
            records.append(rec)
            if gl <= 0:
                print("REVERSAL" if gu < 0 else "UNRESOLVED", rec, flush=True)
    print("s, total shapes, eligible:", s, len(all_seeds), count)
    print("enclosures of minimum (rho(T)-rho(C))*10^9/n in height order:",
          [(min(a for a,b in group[t]), min(b for a,b in group[t]))
           if group[t] else None for t in HEIGHTS], flush=True)

print("comparisons, certified above, certified below, unresolved:",
      len(records), sum(r[0] > 0 for r in records), sum(r[1] < 0 for r in records),
      sum(r[0] <= 0 <= r[1] for r in records))
print("smallest normalized gap lower bound; seed, candidate and comparator certificates:",
      min(records, key=lambda r: r[0]))
print("smallest absolute gap lower bound; seed, candidate and comparator certificates:",
      min(records, key=lambda r: r[0]*(r[2]*(1 << (r[3]+1))-2)))
```
