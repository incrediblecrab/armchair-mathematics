```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx

V = frozenset(range(12))
X = frozenset({0, 1, 2, 6, 7, 8})
Y = V - X
B = frozenset((u, (u+d) % 12) for u in V for d in (-1, 1))
H = frozenset((u, v) for u in Y for v in X)
C = frozenset((u, v) for u in V for v in V if u != v
              and (u, v) not in B and not (u in X and v in Y))

# Enumerate all shores directly, without using interval or SCC generation.
jobs, strong = [], []
for pair in combinations(sorted(V), 2):
    live = V.difference(pair)
    for k in range(1, len(live)):
        for t in combinations(sorted(live), k):
            P = frozenset(t)
            Q = live - P
            base = {(u,v) for u,v in B if u in P and v in Q}
            if len(base) > 1 or base - H:
                continue
            cross = frozenset((u,v) for u,v in C if u in P and v in Q)
            if not base:
                strong.append(cross)
            for e in base or (cross & H):
                jobs.append((e, cross - {e}))
assert len(strong) == 108

def classify(e, forbidden):
    @lru_cache(None)
    def search(fixed):
        A = B | fixed
        r = [(3 if u in X else 4) - sum(a == u for a,b in A) for u in range(12)]
        c = [(4 if v in X else 3) - sum(b == v for a,b in A) for v in range(12)]
        assert min(r+c) >= 0 and sum(r) == sum(c)
        avail = {(u,v) for u,v in C-forbidden-fixed if r[u] and c[v]}
        if (any(sum(a == u for a,b in avail) < r[u] for u in V) or
            any(sum(b == v for a,b in avail) < c[v] for v in V)):
            return "local shortage"
        G = nx.DiGraph()
        for u in V:
            G.add_edge(24, u, capacity=r[u])
            G.add_edge(u+12, 25, capacity=c[u])
        for u,v in sorted(avail):
            G.add_edge(u, v+12, capacity=1)
        n, flow = nx.maximum_flow(G, 24, 25)
        if n != sum(r):
            return "flow deficit"
        chosen = fixed | {(u,v) for u,v in avail if flow[u][12+v]}
        missing = [K & avail for K in strong if not (K & chosen)]
        if not missing:
            return "strong witness"
        # Every strong extension must take one of these crossing arcs.
        for f in sorted(min(missing, key=len)):
            if search(fixed | {f}) == "strong witness":
                return "strong witness"
        return "margins feasible, strength impossible"

    return search(frozenset({e}) - B)

counts = Counter()
for e, forbidden in jobs:
    counts["cycle" if e in B else "chord", classify(e, forbidden)] += 1
print("Raw (arc,S,P) candidates:", len(jobs))
for key, n in sorted(counts.items()):
    print(*key, n, sep=" | ")
```
