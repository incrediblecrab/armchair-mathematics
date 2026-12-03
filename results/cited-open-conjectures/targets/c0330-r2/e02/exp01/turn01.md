```python
from itertools import combinations, permutations
from collections import Counter
import shutil
import numpy as np
import networkx as nx

def direct_path_sat(n, k):
    edges = list(combinations(range(n), 2))
    bit = {e: 1 << i for i, e in enumerate(edges)}
    contains = np.zeros(1 << len(edges), dtype=bool)
    for p in permutations(range(n), k):
        if p[0] < p[-1]:
            contains[sum(bit[tuple(sorted(e))] for e in zip(p, p[1:]))] = True
    for i in range(len(edges)):
        h = 1 << i
        blocks = contains.reshape(-1, 2*h)
        blocks[:, h:] |= blocks[:, :h]
    sat = ~contains
    for i in range(len(edges)):
        h = 1 << i
        sat.reshape(-1, 2*h)[:, :h] &= contains.reshape(-1, 2*h)[:, h:]
    masks = list(map(int, np.flatnonzero(sat)))
    counts = Counter(m.bit_count() for m in masks)
    best = min(counts)
    ex = next(m for m in masks if m.bit_count() == best)
    print("path", (n,k), "graphs", len(contains), "saturated by size", sorted(counts.items()),
          "minimum witness", [e for i,e in enumerate(edges) if ex >> i & 1])
    return best

def embeds_without_isolates(G, k):
    v = [i for i,d in G.degree() if d]
    return len(v) <= k and any(
        all(abs(f[a]-f[b]) > 1 for a,b in G.edges())
        for positions in permutations(range(k), len(v))
        for f in [dict(zip(v,positions))])

atlas = nx.graph_atlas_g()
for k in (4,5):
    q = k+2
    best = direct_path_sat(q,k)
    lo = q*(q-1)//2 - best + 1
    cap = (k-1)*(k-2)//2
    counts = Counter()
    for B in atlas:
        r,b = len(B),B.number_of_edges()
        if not (1 <= r <= k+2 and lo-2*(k+1) <= b <= cap+1): continue
        if not all(d for _,d in B.degree()) or embeds_without_isolates(B,k): continue
        for u,v in list(B.edges()):
            R = B.copy()
            R.remove_edge(u,v)
            if embeds_without_isolates(R,k):
                counts[r,b] += 1
                break
    print("k", k, "candidate complement sizes", (lo,cap+1+2*(k+1)),
          "residual seed isoclasses by (support,edges)", sorted(counts.items()))
print("local enumeration tools", {p:shutil.which(p) for p in ("c++","g++","nauty-labelg","labelg")})
```
