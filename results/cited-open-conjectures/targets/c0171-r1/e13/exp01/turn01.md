```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as sp

S = 10**30
W = [0] + [isqrt(S*S // p) for p in range(1, 65)]
best, tested = {}, Counter()

@lru_cache(None)
def exact_margin(h, hist):
    return sum(c / sp.sqrt(a*b) for (a, b), c in hist) - (h+1)

def scan(n, edges, roots, group, source):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    d = list(map(len, adj))
    base = sum(W[d[u]*d[v]] for u, v in edges)
    for x in roots:
        tested[group] += 1
        dist = [-1]*n
        dist[x] = 0
        queue = [x]
        for u in queue:
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v] = dist[u]+1
                    queue.append(v)
        assert len(queue) == n
        h = dist[queue[-1]]
        k = d[x]+1

        # Exact integer enclosure of S*(R-rad); each edge loses <1 to flooring.
        lo = base + sum(W[k*d[v]] - W[d[x]*d[v]] for v in adj[x])
        lo += W[2*k] + (h-1)*W[4] + W[2] - (h+1)*S
        hi = lo + len(edges) + h+1
        old = best.get(group)
        if old is not None and lo > old["hi"]:
            continue

        dg = d.copy()
        dg[x] = k
        counts = Counter(tuple(sorted((dg[u], dg[v]))) for u, v in edges)
        counts[2, k] += 1
        counts[1, 2] += 1
        if h > 1:
            counts[2, 2] += h-1
        hist = tuple(sorted(counts.items()))
        assert lo == sum(c*W[a*b] for (a,b),c in hist) - (h+1)*S
        val = exact_margin(h, hist)
        if old is not None and hi >= old["lo"]:
            diff = (val-old["margin"]).expand()
            if diff == 0:
                old["ties"] += 1
                continue
            if diff.is_positive:
                continue
            assert diff.is_negative
        best[group] = dict(lo=lo, hi=hi, margin=val, ties=1, edges=edges,
                           x=x, h=h, hist=hist, source=source)

def show(batch):
    for group in sorted(g for g in best if g[0] == batch):
        b = best[group]
        delta = (b["margin"] + sp.Rational(3,2) - sp.sqrt(2)).expand()
        print(group, "tested", tested[group], "ties", b["ties"],
              "min_Delta", delta, "min_R-rad", b["margin"])
        print("  cap_edges", b["edges"], "root", b["x"], "h", b["h"],
              "G_degree_pairs", b["hist"], "source", b["source"], flush=True)

atlas = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 7]
autos = {}
for i, g in enumerate(atlas):
    n = len(g)
    gm = nx.algorithms.isomorphism.GraphMatcher(g, g)
    autos[i] = [tuple(f[j] for j in range(n)) for f in gm.isomorphisms_iter()]

# A rooted cap minus its root is an arbitrary (possibly disconnected)
# atlas graph. Two attachments to the same parent are equivalent exactly
# when their neighbor subsets are in the same parent-automorphism orbit.
for i, g in enumerate(atlas):
    n = len(g)
    E = tuple(g.edges())
    comps = [sum(1 << v for v in comp) for comp in nx.connected_components(g)]
    seen = set()
    for mask in range(1, 1 << n):
        if mask in seen or len(E)+mask.bit_count() < n+1:
            continue
        if not all(mask & c for c in comps):
            continue
        nbr = [v for v in range(n) if mask >> v & 1]
        seen.update(sum(1 << f[v] for v in nbr) for f in autos[i])
        scan(n+1, E+tuple((v,n) for v in nbr), [n], ("cap_order",n+1), None)
show("cap_order")

# One representative per core-edge orbit; try every vertex after subdivision.
# Counts here are rooted presentations, not isomorphism-class counts.
for i, g in enumerate(atlas):
    n = len(g)
    E = tuple(g.edges())
    if len(E) < n or not nx.is_connected(g):
        continue
    seen = set()
    for u, v in E:
        if tuple(sorted((u,v))) in seen:
            continue
        seen.update(tuple(sorted((f[u],f[v]))) for f in autos[i])
        rest = tuple(e for e in E if e != (u,v))
        for length in range(2, 9):
            N = n+length-1
            path = [u, *range(n,N), v]
            edges = rest + tuple(zip(path,path[1:]))
            scan(N, edges, range(N), ("replacement_length",length),
                 (E,(u,v)))
show("replacement_length")
```
