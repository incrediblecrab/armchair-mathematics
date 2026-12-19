```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict
import networkx as nx

# Resolve the last 1,008 labelled cases into orbits and extract a short
# obstruction per orbit. Only k=8 reached the saturation test.
def mask(xs):
    return sum(1 << x for x in xs)

def labels(m):
    return ''.join(str(v) for v in range(8) if m >> v & 1)

W = [w for w in range(256) if w.bit_count() == 4]
singletons = tuple(1 << v for v in range(8))
def obstruction(nontrivial):
    holes = (0,) + singletons + nontrivial
    pairs = list(combinations_with_replacement(holes, 2))
    forced = {255 ^ (a | b) for a, b in pairs if (a | b).bit_count() == 4}
    if len(forced) > 8:
        return
    deg = [sum(bool(w & i) for w in forced) for i in singletons]
    if max(deg, default=0) > 4:
        return
    sat = mask(v for v, d in enumerate(deg) if d == 4)
    allowed = forced | {w for w in W if not w & sat}
    missed = [(a, b) for a, b in pairs if not any(w & (a | b) == 0 for w in allowed)]
    if missed:
        a, b = min(missed, key=lambda ab: ((ab[0] | ab[1]).bit_count(), ab))
        return sorted(map(labels, forced)), labels(sat), (labels(a), labels(b)), len(missed)

graphs = defaultdict(list)
for g in nx.graph_atlas_g():
    if len(g) != 7 or g.number_of_edges() > 8:
        continue
    for d in range(min(2, 8-g.number_of_edges())+1):
        for ns in combinations(range(7), d):
            h = g.copy()
            h.add_node(7)
            h.add_edges_from((7, v) for v in ns)
            if min(dict(h.degree()).values()) != d:
                continue
            key = tuple(sorted((h.degree(v), tuple(sorted(h.degree(i) for i in h[v])))
                               for v in h))
            if not any(nx.is_isomorphic(h, q) for q in graphs[key]):
                graphs[key].append(h)

covered = set()
sizes = []
for bucket in graphs.values():
    for g in bucket:
        edges = tuple(sorted(mask(e) for e in g.edges()))
        triangles = [mask(t) for t in combinations(range(8), 3)
                     if all(g.has_edge(i, j) for i, j in combinations(t, 2))
                     and all(mask(t) & e for e in edges)]
        for ts in combinations(triangles, 8-len(edges)):
            if any((a | b).bit_count() > 4 for a, b in combinations(ts, 2)):
                continue
            H = tuple(sorted(edges + ts))
            if H in covered or not obstruction(H):
                continue
            elems = [tuple(i for i in range(8) if m >> i & 1) for m in H]
            orbit = {tuple(sorted(mask(p[i] for i in inds) for inds in elems))
                     for p in permutations(range(8))}
            assert not (orbit & covered)
            covered.update(orbit)
            rep = min(orbit)
            assert all(obstruction(o) is not None for o in orbit)
            sizes.append(len(orbit))
            print("orbit size", len(orbit), "nontrivial holes", list(map(labels, rep)),
                  "forced, saturated, missed pair, number of missed pairs", obstruction(rep))
assert len(covered) == 1008
print("Saturation cases partitioned:", sorted(sizes), "total", len(covered))
```
