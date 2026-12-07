```python
import itertools as it
from collections import Counter
import networkx as nx

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def adj(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def has_p6(a):
    def extend(u, allowed, length):
        if length == 6:
            return True
        return any(extend(v, allowed & ~a[u] & ~(1 << v), length+1)
                   for v in bits(a[u] & allowed))
    full = (1 << len(a)) - 1
    return any(extend(u, full ^ (1 << u), 1) for u in range(len(a)))

def append_vertex(a, mask):
    return tuple(m | (((mask >> j) & 1) << len(a)) for j,m in enumerate(a)) + (mask,)

def parked(a, Q):
    # One mobile cop anywhere in a; the robber must stay in Q.
    closed = [m | (1 << j) for j,m in enumerate(a)]
    safe = [Q & ~m for m in closed]
    while True:
        reply = [sum(1 << r for r in bits(Q) if closed[r] & s) for s in safe]
        new = safe.copy()
        for c in range(len(a)):
            for v in bits(closed[c]):
                new[c] &= reply[v]
        if new == safe:
            return all(safe)
        safe = new

cores = {}
atlas = nx.graph_atlas_g()
for d in (9,8,7):
    w = 13-d
    stats = Counter()
    specs = []
    for i,G in enumerate(atlas):
        if len(G) != w:
            continue
        stats["all"] += 1
        a = adj(G)
        if has_p6(a):
            continue
        stats["P6-free"] += 1
        resistant = []
        for comp in nx.connected_components(G):
            Q = sum(1 << v for v in comp)
            if len(comp) >= 4 and parked(a,Q):
                resistant.append(Q)
        if not resistant:
            continue
        assert len(resistant) == 1
        Q, = resistant
        masks = []
        for m in range(1 << w):
            ax = append_vertex(a,m)
            # Each row vertex has a guard neighbor anticomplete to W.
            if not has_p6(append_vertex(ax,1 << w)) and parked(ax,Q):
                masks.append(m)
        cores[i] = (d,a,Q,tuple(masks))
        specs.append((i,Q.bit_count(),len(masks)))
        stats["resistant"] += 1
    print("d =",d,dict(stats)," (atlas index, |Q|, single-row masks):",specs)
```
