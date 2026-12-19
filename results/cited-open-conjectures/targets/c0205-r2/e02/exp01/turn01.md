```python
from collections import Counter
from functools import lru_cache
from tempfile import NamedTemporaryFile
import networkx as nx
import numpy as np

def marked_tree(G, root, mark):
    def visit(v, parent):
        children = sorted((visit(w, v) for w in G[v] if w != parent),
                          key=lambda p: p[0])
        code = ("[" if v == mark else "(") + "".join(c for c, _ in children) + ")"
        return code, [v] + [w for _, order in children for w in order]
    return visit(root, None)

templates = set()
orientations = set()
balanced = 0
for G in nx.nonisomorphic_trees(12):
    if max(dict(G.degree()).values()) > 4:
        continue
    color = nx.bipartite.color(G)
    if sum(color.values()) != 6:
        continue
    balanced += 1
    for side in (0, 1):
        left = [v for v in G if color[v] == side]
        right = [v for v in G if color[v] != side]
        orientations.add(min(marked_tree(G, v, None)[0] for v in left))
        for zt in left:
            for zh in right:
                if G.has_edge(zt, zh):
                    continue
                _, order = marked_tree(G, zt, zh)
                rows = [v for v in order if color[v] == side]
                cols = [zh] + [v for v in order if color[v] != side and v != zh]
                templates.add(tuple(sum(1 << j for j, v in enumerate(cols) if v in G[u])
                                    for u in rows))
print("balanced uncolored trees, oriented trees, marked oriented trees:",
      balanced, len(orientations), len(templates), flush=True)

# In the bipartite representation include all identity edges. In each
# 5-by-6 low-to-high half, the two matched low vertices need degree 3
# and the three unmatched low vertices need degree 4 within that half.
# The z identity is mandatory but never a criticality target.
@lru_cache(None)
def low_capacity(inside, outside):
    # Forbid a rectangle U x J. For m=0,1,2 selected matched low
    # vertices, find max |U|. The inequalities are the integral
    # bipartite-flow cut criterion for the prescribed margins.
    ip = [0] + list(np.cumsum(inside).tolist())
    op = [0] + list(np.cumsum(outside).tolist())
    ans = []
    for m in range(3):
        best = -100
        for t in range(3, -1, -1):
            if all(ip[p] + op[q] <=
                   m*min(3,q) + t*min(4,q) +
                   (2-m)*min(3,p+q) + (3-t)*min(4,p+q)
                   for p in range(len(ip)) for q in range(len(op))):
                best = m+t
                break
        ans.append(best)
    return ans

@lru_cache(None)
def half(d):
    def profile(mask, bit):
        return tuple(sorted((d[i] for i in range(6) if (mask >> i) & 1 == bit),
                            reverse=True))
    return np.array([low_capacity(profile(s, 1), profile(s, 0)) for s in range(64)],
                    dtype=np.int16)

bits = np.array([[(s >> i) & 1 for i in range(6)] for s in range(64)],
                dtype=np.int32)
sizes = bits.sum(axis=1)
need = 9 - sizes[:, None] - sizes[None, :]
hist = Counter()
survivors = []
z_pruned = 0
for rows in sorted(templates):
    edges = [(i,j) for i in range(6) for j in range(6) if rows[i] >> j & 1]
    assert len(edges) == 11 and (0,0) not in edges
    if sum(i == 0 for i,j in edges) == 4 or sum(j == 0 for i,j in edges) == 4:
        z_pruned += 1
        continue
    fixed = edges + [(0,0)]
    rd = tuple(5 - sum(u == i for u,v in fixed) for i in range(6))
    cd = tuple(5 - sum(v == i for u,v in fixed) for i in range(6))
    assert sum(rd) == sum(cd) == 18
    # I: high rows on the tail side. J: high columns on the head side.
    # A critical arc needs a sole crossing with |A|+|B|=11-2=9.
    # The two low sets may not contain opposite ends of a matching arc.
    L, R = half(cd), half(rd)
    mx = np.maximum.reduce([R[:, b, None] + L[None, :, a]
                            for a in range(3) for b in range(3-a)])
    er = bits @ np.array([sum(1 << k for k,(u,v) in enumerate(fixed) if u == i)
                          for i in range(6)], dtype=np.int32)
    ec = bits @ np.array([sum(1 << k for k,(u,v) in enumerate(fixed) if v == i)
                          for i in range(6)], dtype=np.int32)
    crossing = er[:, None] & ec[None, :]
    valid = (need >= 0) & (mx >= need) & ((crossing & (crossing-1)) == 0)
    possible = int(np.bitwise_or.reduce(crossing[valid], initial=0)) & 2047
    hist[possible.bit_count()] += 1
    if possible == 2047:
        survivors.append(rows)

print("forced unmatched-z incidence prunes:", z_pruned)
print("remaining marked trees by number of individually witnessable heavy arcs:",
      sorted(hist.items()))
assert sum(hist.values()) + z_pruned == len(templates)
with NamedTemporaryFile(prefix="marked_heavy_trees_", suffix=".npz",
                        dir=".", delete=False) as f:
    np.savez_compressed(f, survivors=np.array(survivors, dtype=np.uint8).reshape(-1,6))
    print("survivors for simultaneous completion:", len(survivors), "file:", f.name)
```
