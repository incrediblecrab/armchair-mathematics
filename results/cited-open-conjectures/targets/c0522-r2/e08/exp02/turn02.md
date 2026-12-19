```python
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import importlib.util
import pickle
import numpy as np
import networkx as nx

W = Path("/tmp/sixcell28_68g5ljht")
spec = importlib.util.spec_from_file_location("sixcell", W / "search.py")
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)
with (W / "results.pkl").open("rb") as f:
    done, records = pickle.load(f)
P, Q = s.templates()
assert done == [len(P), len(Q)]
P, Q = set(map(int, P)), set(map(int, Q))
ext = {r[0]: r for group in records for r in group}

# Recover every eligible template using degrees from the actual edge types.
Z = np.arange(1 << 20, dtype=np.int32)
lo, hi = np.full(len(Z), 28, np.int32), np.zeros_like(Z)
for v in s.start:
    counts = Counter(t for t in s.ET[v] if t >= 0)
    d = sum(m * s.on(Z, t) for t, m in counts.items())
    lo = np.minimum(lo, d)
    hi = np.maximum(hi, d)
Z = Z[(lo >= 16) & (lo != hi)]
canon = Z.copy()
for i, j in [(0, 1), (1, 0), (1, 1)]:
    perm = [0, 1, 2+i, 3-i, 4+j, 5-j]
    Y = np.zeros_like(Z)
    for (a, b), t in s.bits.items():
        Y |= ((Z >> t) & 1) << s.bits[tuple(sorted((perm[a], perm[b])))]
    for a in range(1, 6):
        Y |= ((Z >> s.diag(a)) & 1) << s.diag(perm[a])
    canon = np.minimum(canon, Y)
orbit_size = Counter(map(int, canon))
assert len(orbit_size) == 3168 and P | Q <= orbit_size.keys()

# Test uncolored isomorphism, allowing even isomorphisms that move cell boundaries.
# Collapse maximal twin classes. Their sizes and internal adjacency restore G exactly.
def quotient(z):
    g = s.graph(z)
    unseen = set(range(28))
    classes = []
    while unseen:
        u = min(unseen)
        C = sorted(v for v in unseen if not ((g[u] ^ g[v]) & ~((1 << u) | (1 << v))))
        classes.append(C)
        unseen.difference_update(C)
    H = nx.Graph()
    for a, C in enumerate(classes):
        u = C[0]
        tri = sum((g[u] & g[v]).bit_count() for v in s.verts(g[u])) // 2
        lab = (len(C), int(len(C) > 1 and bool(g[u] & (1 << C[-1]))),
               g[u].bit_count(), tri)
        H.add_node(a, label=lab)
    for a, b in combinations(range(len(classes)), 2):
        if g[classes[a][0]] & (1 << classes[b][0]):
            H.add_edge(a, b)
    labs = [H.nodes[a]["label"] for a in H]
    key = tuple(sorted((labs[a], tuple(sorted(labs[b] for b in H[a]))) for a in H))
    return key, H

buckets = defaultdict(list)
iso_groups = {}
for z in sorted(orbit_size):
    key, H = quotient(z)
    for u, J in buckets[key]:
        if nx.is_isomorphic(H, J, node_match=lambda x, y: x["label"] == y["label"]):
            iso_groups[u].append(z)
            break
    else:
        buckets[key].append((z, H))
        iso_groups[z] = [z]
assert all(len({z in ext for z in group}) == 1 for group in iso_groups.values())
print("uncolored isomorphism classes, extendable classes, extendable labeled templates:",
      len(iso_groups), sum(u in ext for u in iso_groups),
      sum(orbit_size[z] for z in ext))
print("whole-bad extendable (bad-signatures, indispensable-edges, edges) histogram:",
      sorted(Counter((r[1], r[4], r[5]) for r in records[0]).items()))
print("maximum indispensable edges and minimum removable edges overall:",
      max(r[4] for r in ext.values()), min(r[5]-r[4] for r in ext.values()))

# Independent audit of the highest indispensable-edge fraction using literal
# vertex masks (no signature compression in the matching recurrence itself).
s.prepare()
z, _, _, flags, I, E = max(ext.values(), key=lambda r: r[4] / r[5])
g = s.graph(z)
ALL = (1 << 28) - 1
@lru_cache(maxsize=180000)
def pm(A):
    if not A:
        return 1
    bit = A & -A
    return sum(pm(A ^ bit ^ (1 << v)) for v in s.verts(g[bit.bit_length()-1] & A))

floor, argmin, bad = {}, {}, []
for h in s.half:
    A = s.masks[h]
    p, q = pm(A), pm(ALL ^ A)
    assert bool(p) == bool(q)
    if not p:
        bad.append(list(s.verts(A)))
        continue
    for u, v in combinations(s.verts(A), 2):
        t = s.ET[u][v]
        if not (g[u] & (1 << v)) or floor.get(t) == 0:
            continue
        left = p - pm(A ^ (1 << u) ^ (1 << v))
        if left < floor.get(t, 10**9):
            floor[t] = left
            argmin[t] = (u, v, list(s.verts(A)), p, q)
assert sum(1 << t for t, m in floor.items() if m == 0) == flags
print("audited z, I, E:", z, I, E)
print("clique cells:", [a for a in range(1, 6) if s.on(z, s.diag(a))])
print("complete joins:", [pair for pair, t in s.bits.items() if t != s.exc and s.on(z, t)])
print("exceptional join:", "crown" if s.on(z, s.exc) else "matching")
print("bad half representatives:", bad)
print("minimum surviving PM count on good halves containing a deleted edge, by type:",
      sorted(floor.items()))
print("individual forced-edge witnesses (edge endpoints, half, P(half), P(complement)):",
      [(t, argmin[t]) for t in sorted(floor) if floor[t] == 0])
```
