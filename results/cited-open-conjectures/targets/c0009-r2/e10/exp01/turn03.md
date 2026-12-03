```python
import hashlib
import itertools as it
import json
import tempfile
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np

# Exhaust the subbranch in which the six vertices of T have at most
# two distinct full blue neighborhoods. Distinct twin classes in T
# may be completely joined or completely nonadjacent.
cores = []
cache = {}
marked = Counter()
profiles = set()
where = {}
hist = Counter()

def compositions(total, k):
    for cuts in it.combinations(range(1, total), k-1):
        yield tuple(b-a for a, b in zip((0,)+cuts, cuts+(total,)))

def get_core(r, linked, sa, sb):
    key = (r, linked, sa, sb)
    if key in cache:
        return cache[key]
    types = [('A', m) for m in sa] + [('B', m) for m in sb] + [('T', i) for i in range(r)]
    def edge(x, y):
        (u, a), (v, b) = x, y
        if u == v:
            return u == 'T' and a != b and linked
        if v == 'T':
            return bool(a & (1 << b))
        return not (a & b)
    s = len(types)
    adj = np.zeros((s, s), dtype=np.int16)
    for i, j in it.combinations(range(s), 2):
        adj[i,j] = adj[j,i] = edge(types[i], types[j])
    assert not np.any((adj @ adj) * adj)
    # Every red pair needs a common blue neighbor; checking the
    # diagonal as well ensures saturation within each expanded class.
    if not np.all(adj | (adj @ adj > 0)):
        cache[key] = None
        return None
    if r == 2 and np.array_equal(adj[-1], adj[-2]):
        cache[key] = None  # counted with r=1
        return None
    g = nx.from_numpy_array(adj, create_using=nx.Graph)
    cliques = list(nx.find_cliques(nx.complement(g)))
    ci = np.zeros((s, len(cliques)), dtype=np.int16)
    for j, q in enumerate(cliques):
        ci[q, j] = 1

    rows = list(map(tuple, adj.tolist()))
    uniq = list(dict.fromkeys(rows))
    group = [uniq.index(row) for row in rows]
    inds = [group.index(i) for i in range(len(uniq))]
    h = nx.from_numpy_array(adj[np.ix_(inds, inds)])
    for cid, rep in enumerate(cores):
        if len(rep) != len(h) or rep.number_of_edges() != h.number_of_edges():
            continue
        maps = list(nx.isomorphism.GraphMatcher(rep, h).isomorphisms_iter())
        if maps:
            break
    else:
        cid = len(cores)
        cores.append(h)
        maps = list(nx.isomorphism.GraphMatcher(h, h).isomorphisms_iter())
    perms = [tuple(f[j] for j in range(len(h))) for f in maps]
    cache[key] = (cid, group, perms, adj, ci)
    return cache[key]

for t, linked in [((6,), False)] + [
    ((a, 6-a), joined) for a in range(1, 4) for joined in (False, True)
]:
    r = len(t)
    masks = tuple(m for m in range(1 << r) if not (linked and m == 3))
    # Every independent S in T needs at least |S| neighbors on EACH
    # side; otherwise S and the untouched part of that side are red.
    independent = [m for m in masks if m]
    sides = {}
    for k in range(1, len(masks)+1):
        for other in it.combinations(masks[1:], k-1):
            sup = (0,) + other  # the marked endpoints have mask zero
            vals = []
            for weights in compositions(13, k):
                if all(sum(w for m, w in zip(sup, weights) if m & q)
                       >= sum(t[i] for i in range(r) if q >> i & 1)
                       for q in independent):
                    vals.append(weights)
            if vals:
                sides[sup] = np.asarray(vals, dtype=np.int16)
    before = len(profiles)
    for sa, sb in it.combinations_with_replacement(sorted(sides), 2):
        info = get_core(r, linked, sa, sb)
        if info is None:
            continue
        cid, group, perms, adj, ci = info
        wa, wb = sides[sa], sides[sb]
        for ai, a in enumerate(wa):
            z = wb[ai:] if sa == sb else wb
            w = np.column_stack((np.broadcast_to(a, (len(z), len(a))), z,
                                 np.broadcast_to(t, (len(z), r))))
            deg = w @ adj
            edges = (w * deg).sum(axis=1) // 2
            good = (edges >= 190) & (deg.max(axis=1) <= 13) & ((w @ ci).max(axis=1) <= 13)
            for i in np.flatnonzero(good):
                weights = tuple(map(int, w[i]))
                assert sum(weights) == 32
                marked[t, linked] += 1
                cw = [0] * len(cores[cid])
                for j, x in zip(group, weights):
                    cw[j] += x
                can = min(tuple(cw[j] for j in p) for p in perms)
                p = (cid, can)
                if p not in profiles:
                    profiles.add(p)
                    hist[cid, int(edges[i])] += 1
                    where[p] = [list(t), int(linked), list(sa), list(sb), list(weights)]
    print("T weights", t, "T joined", linked, "marked weight assignments up to side swap",
          marked[t, linked], "new unmarked graphs", len(profiles)-before, flush=True)

records = []
for cid, g in enumerate(cores):
    ps = sorted(w for i,w in profiles if i == cid)
    if not ps:
        continue
    e = sorted([min(i,j), max(i,j)] for i,j in g.edges())
    print("core", cid, "n", len(g), "edges", e, "profiles", len(ps),
          "blue-edge histogram", sorted((m,v) for (j,m),v in hist.items() if j == cid),
          "first weights", ps[0], flush=True)
    records.append(dict(cid=cid, edges=e, profiles=ps,
                        marked_representatives=[where[cid,w] for w in ps]))
data = json.dumps(records, separators=(",", ":")).encode()
with tempfile.NamedTemporaryFile(prefix="marked32-two-T-", suffix=".json", delete=False) as f:
    f.write(data)
    filename = f.name
print("TOTAL unmarked graphs", len(profiles), "weighted cores", len(records),
      "catalogue", filename, "sha256", hashlib.sha256(data).hexdigest(), flush=True)
```
