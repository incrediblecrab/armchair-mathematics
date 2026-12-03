```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt

import networkx as nx
import numpy as np
import sympy as sp

# Focus on cycle rank exactly five. Start with a cycle of length s, and
# add a private common neighbor to the endpoints of each of four chosen
# edges, retaining those edges. Attach one leaf to each vertex in any
# nonempty subset of the resulting core, including its four new vertices.
S = 10**12
I = np.array([0] + [isqrt(S*S // p) for p in range(1, 26)], dtype=np.int64)

def core(s, ears):
    G = nx.cycle_graph(s)
    for j, i in enumerate(ears, s):
        G.add_edges_from(((i, j), (j, (i+1) % s)))
    return G

def representative(s, ears):
    return min(tuple(sorted((a*i+b) % s for i in ears))
               for a in (-1, 1) for b in range(s))

# Adding leaves at a mask raises the core radius by one iff every old
# center has a farthest vertex in the mask. No new leaf can be a center.
def radius_profile(G):
    ecc, far = [], []
    for v in G:
        ds = nx.single_source_shortest_path_length(G, v)
        assert len(ds) == len(G)
        e = max(ds.values())
        ecc.append(e)
        far.append(sum(1 << w for w, d in ds.items() if d == e))
    r = min(ecc)
    return r, tuple(f for f, e in zip(far, ecc) if e == r)

def radii(mask, profile):
    r, far = profile
    up = np.ones(mask.shape, dtype=bool)
    for f in far:
        up &= (mask & f) != 0
    return r + up.astype(np.int64)

def bit(mask, v):
    return (mask >> v) & 1

def materialize(G, mask):
    H = G.copy()
    for v in G:
        if (mask >> v) & 1:
            H.add_edge(v, len(G)+v)
    return H

def terms(G):
    return Counter(G.degree[u]*G.degree[v] for u, v in G.edges)

def expr(c):
    return sum((n/sp.sqrt(p) for p, n in c.items() if n), sp.S.Zero)

@lru_cache(None)
def exact_sign(key):
    s = sp.sign(sp.radsimp(expr(dict(key))))
    assert s in (-1, 0, 1)
    return int(s)

def sgn(c):
    return exact_sign(tuple(sorted((p, v) for p, v in c.items() if v)))

best = None
rows = []
for s in range(4, 13):
    row = Counter()
    for ears in combinations(range(s), 4):
        if ears != representative(s, ears):
            continue
        row["cores"] += 1
        G = core(s, ears)
        n = len(G)
        E = list(G.edges)
        assert len(E)-n+1 == 5 and not list(nx.bridges(G))
        mask = np.arange(1, 1 << n, dtype=np.int64)
        row["tested"] += len(mask)

        # All original core edges are nonbridges. All new edges are bridges.
        for u, v in E:
            du = G.degree[u] + bit(mask, u)
            dv = G.degree[v] + bit(mask, v)
            change = -I[du*dv]
            for z, other, dz in ((u, v, du), (v, u, dv)):
                change += bit(mask, z)*(I[dz-1]-I[dz])
                for w in G[z]:
                    if w != other:
                        dw = G.degree[w] + bit(mask, w)
                        change += I[(dz-1)*dw] - I[dz*dw]
            # Each individual weight scaled by S differs from its floor
            # by <1. There are at most 1+2*(4+4)=17 local terms.
            keep = change > 17
            for j in np.flatnonzero(abs(change) <= 17):
                H = materialize(G, int(mask[j]))
                old = terms(H)
                H.remove_edge(u, v)
                dc = terms(H)
                dc.subtract(old)
                keep[j] = sgn(dc) > 0
            mask = mask[keep]
            if not len(mask):
                break
        row["all_delta_positive"] += len(mask)
        if not len(mask):
            continue

        r = radii(mask, radius_profile(G))
        for u, v in E:
            G.remove_edge(u, v)
            rr = radii(mask, radius_profile(G))
            G.add_edge(u, v)
            assert np.all(rr >= r)
            keep = rr == r
            mask, r = mask[keep], r[keep]
            if not len(mask):
                break
        row["survived"] += len(mask)
        if not len(mask):
            continue

        lower = S*(1-r)
        deg = [G.degree[v] + bit(mask, v) for v in range(n)]
        for u, v in E:
            lower += I[deg[u]*deg[v]]
        for v in range(n):
            lower += bit(mask, v)*I[deg[v]]
        error = len(E)+n
        # lower <= S*M < lower+error. Check every possible nonpositive
        # margin exactly, and every mask that could attain this core's min.
        for j in np.flatnonzero(lower <= 0):
            H = materialize(G, int(mask[j]))
            c = terms(H)
            c[1] += 1-int(r[j])
            row["negative"] += int(sgn(c) < 0)
        if best is not None and int(lower.min()) > best[0]:
            continue
        for j in np.flatnonzero(lower <= lower.min()+error):
            if best is not None and int(lower[j]) > best[0]:
                continue
            m = int(mask[j])
            H = materialize(G, m)
            c = terms(H)
            c[1] += 1-int(r[j])
            diff = c.copy()
            if best is not None:
                diff.subtract(best[1])
            if best is None or sgn(diff) < 0:
                best = (int(lower[j])+error, c, s, ears, m)
    rows.append(row)
    print("s, cores, tested, all_delta_positive, survived, negative:",
          s, *(row[x] for x in ("cores", "tested", "all_delta_positive",
                               "survived", "negative")), flush=True)

print("Totals:", dict(sum(rows, Counter())))
if best is not None:
    _, c, s, ears, m = best
    G = core(s, ears)
    H = materialize(G, m)
    ecc = nx.eccentricity(H)
    r = min(ecc.values())
    pairs = Counter(tuple(sorted((H.degree[u], H.degree[v]))) for u, v in H.edges)
    old = terms(H)
    checks = Counter()
    for u, v in G.edges:
        H.remove_edge(u, v)
        dc = terms(H)
        dc.subtract(old)
        checks[(sgn(dc), nx.radius(H)-r)] += 1
        H.add_edge(u, v)
    print("Best: s, chosen cycle-edge indices, leaf parents:",
          s, ears, [v for v in G if (m >> v) & 1])
    print("Eccentricity counts:", sorted(Counter(ecc.values()).items()))
    print("Edge-degree counts:", sorted(pairs.items()))
    print("M =", sp.simplify(expr(c)))
    print("Rechecked deletions (sign of delta_R, delta_radius):", dict(checks))
```
