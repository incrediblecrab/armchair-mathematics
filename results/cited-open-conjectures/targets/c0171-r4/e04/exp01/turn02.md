```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt
import networkx as nx
import sympy as sp

# Concrete BFS census on one representative of each bridgeless atlas core.
# Tail placements are labelled relative to that representative, not quotiented
# by its automorphisms. The order-independent bound from turn 1 covers larger cores.
D = 10**16
lo = [0] + [isqrt(D*D//p) for p in range(1, 50)]
hi = [0] + [lo[p] + (p*lo[p]**2 != D*D) for p in range(1, 50)]

@cache
def radical(products):
    return sum((1/sp.sqrt(p) for p in products), sp.S.Zero)

@cache
def deletion_lowers(du, dv, Nu, Nv):
    before = tuple(sorted([du*dv] + [du*x for x in Nu] + [dv*x for x in Nv]))
    after = tuple(sorted([(du-1)*x for x in Nu] + [(dv-1)*x for x in Nv]))
    if sum(lo[p] for p in before) > sum(hi[p] for p in after):
        return True
    if sum(hi[p] for p in before) <= sum(lo[p] for p in after):
        return False
    return bool(sp.simplify(radical(before)-radical(after)) > 0)

def reduced(adj):
    branch = {i for i, a in enumerate(adj) if len(a) != 2}
    for v in branch:
        for x in adj[v]:
            prev, u, length = v, x, 1
            while u not in branch:
                a, b = adj[u]
                prev, u = u, (b if a == prev else a)
                length += 1
            if length > (4 if u == v else 3):
                return False
    return True

def bfs_radius(adj):
    ecc = []
    for root in range(len(adj)):
        dist = [-1]*len(adj)
        dist[root] = 0
        queue = [root]
        for u in queue:
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v] = dist[u]+1
                    queue.append(v)
        assert len(queue) == len(adj)
        ecc.append(max(dist))
    return min(ecc)

counts = Counter()
best = None
witness = None
for H in nx.graph_atlas_g():
    q = len(H)
    if q < 3 or min(dict(H.degree()).values()) < 2:
        continue
    if not nx.is_connected(H) or next(nx.bridges(H), None) is not None:
        continue
    E = tuple(H.edges())
    options = [(v, l) for v in range(q) for l in (1, 2, 3)]
    for t in (0, 1, 2):
        for tails in combinations_with_replacement(options, t):
            n = q + sum(l for v, l in tails)
            if n % 2 == 0:
                continue
            bases = Counter(v for v, l in tails)
            deg = [H.degree(v)+bases[v] for v in range(q)]
            if max(deg) > 7:
                continue
            m = min(deg[u]*deg[v] for u, v in E)
            if any(deg[u]*deg[v] == m and u not in bases and v not in bases
                   for u, v in E):
                continue
            adj = [list(H[v]) for v in range(q)]
            for v, length in tails:
                for _ in range(length):
                    w = len(adj)
                    adj[v].append(w)
                    adj.append([v])
                    v = w
            if not reduced(adj):
                continue
            counts[t, "BFS"] += 1
            r = bfs_radius(adj)
            if n-2*r != 5:
                continue
            counts[t, "b5"] += 1
            d = list(map(len, adj))
            products = tuple(sorted(d[u]*d[v] for u in range(n)
                                    for v in adj[u] if u < v))
            sl = n*D-2*sum(hi[p] for p in products)
            su = n*D-2*sum(lo[p] for p in products)
            assert su < 5*D or bool(5 >= n-2*radical(products))
            if best is None or sl > best[1] or (
                su >= best[0] and (n, products) != best[2:] and
                bool(sp.simplify(n-best[2]-2*(radical(products)-radical(best[3]))) > 0)
            ):
                best = (sl, su, n, products)
                witness = (q, E, tails, r)
            if not any(deletion_lowers(
                d[u], d[v], tuple(sorted(d[x] for x in adj[u] if x != v)),
                tuple(sorted(d[x] for x in adj[v] if x != u))) for u, v in E):
                counts[t, "no improving deletion"] += 1

for t in range(3):
    print("tails, BFS placements, b=5, b=5 with no improving deletion:",
          t, *(counts[t, key] for key in ("BFS", "b5", "no improving deletion")))
if best:
    print("largest S in census:", sp.simplify(best[2]-2*radical(best[3])))
    print("witness (core order, core edges, (base,length) pairs, BFS radius):", witness)
```
