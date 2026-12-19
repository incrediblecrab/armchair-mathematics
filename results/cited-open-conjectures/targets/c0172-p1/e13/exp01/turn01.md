```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import perm
from shutil import which
import networkx as nx
import numpy as np

print("generators", {x: which(x) for x in
      ("geng", "nauty-geng", "plantri", "planarg", "nauty-planarg")})

pc = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)

@lru_cache(None)
def words(n):
    rows = [(0,)]
    for _ in range(1, n):
        rows = [r + (c,) for r in rows for c in range(min(4, max(r)+2))]
    w = np.array(rows, dtype=np.uint8)
    return w, (1 << w).astype(np.uint8), np.array([perm(4, max(r)+1) for r in rows])

def seen(bits, vs):
    return np.bitwise_or.reduce(bits[:, list(vs)], axis=1)

def markings(g):
    _, bits, _ = words(len(g))
    hi = [v for v in g if g.degree(v) >= 4]
    ok = [pc[seen(bits, g[v])] >= min(3, g.degree(v)) for v in g]
    base = np.ones(len(bits), dtype=bool)
    for v in g:
        if v not in hi:
            base &= ok[v]
    if not base.any():
        return []
    def possible(t):
        a = base.copy()
        for v in t:
            a &= ok[v]
        return a.any()
    return [t for k in (2, 3) for t in combinations(hi, k)
            if not possible(t) and all(possible(t[:i]+t[i+1:]) for i in range(k))]

def faces(rot):
    nxt = {(u,v): (v,ns[(i+1) % len(ns)])
           for v,ns in enumerate(rot) for i,u in enumerate(ns)}
    unused = set(nxt)
    fs = []
    while unused:
        dart = min(unused)
        walk = []
        while dart in unused:
            unused.remove(dart)
            walk.append(dart[0])
            dart = nxt[dart]
        fs.append(tuple(walk))
    return fs

def canonical_cycle(f):
    return min(s[i:]+s[:i] for s in (f,f[::-1]) for i in range(len(f)))

def placements(g):
    rotations = []
    for v in range(len(g)):
        ns = sorted(g[v])
        rotations.append([(ns[0],)+p for p in permutations(ns[1:])])
    first = next((v for v in g if len(rotations[v]) > 1), None)
    if first is not None:
        rotations[first] = [r for r in rotations[first] if r[1] < r[-1]]
    out = set()
    for rot in product(*rotations):
        fs = faces(rot)
        if len(fs) != 2 - len(g) + g.number_of_edges():
            continue
        for i, f in enumerate(fs):
            others = fs[:i]+fs[i+1:]
            if all(len(h) >= 3 and len(set(h)) == len(h) for h in others):
                out.add((canonical_cycle(f), tuple(sorted(map(canonical_cycle, others)))))
    return sorted(out)

cores = []
for g in nx.graph_atlas_g():
    if len(g) < 5 or not nx.is_connected(g) or min(dict(g.degree()).values()) < 2:
        continue
    ts = markings(g)
    if ts and nx.check_planarity(g)[0]:
        cores.append((g,ts))
print("atlas cores (order, graph6, minimal markings):",
      [(len(g),nx.to_graph6_bytes(g,header=False).strip().decode(),ts) for g,ts in cores])

# First filling slice: one new vertex adjacent to every corner of each
# nontriangular bounded face, no change to triangles. The row for a fixed
# center color contributes that same bit jointly to every corner.
for g,ts in cores:
    w,bits,weight = words(len(g))
    base = [seen(bits,g[v]) for v in g]
    ps = placements(g)
    by_centers = Counter()
    best = None
    joint_gap = None
    repaired_only = 0
    for outer, bounded in ps:
        holes = [f for f in bounded if len(f)>3]
        by_centers[len(holes)] += 1
        internal = np.ones(len(w), dtype=bool)
        for f in holes:
            internal &= pc[seen(bits,f)] >= 3
        incident = [[j for j,f in enumerate(holes) if v in f] for v in g]
        individually = np.zeros((len(g),len(w)), dtype=bool)
        jointly = np.zeros(len(w), dtype=bool)
        total = 0
        wit = None
        for ext in product(range(4),repeat=len(holes)):
            all_ok = internal.copy()
            for v in g:
                extra = 0
                for j in incident[v]:
                    extra |= 1 << ext[j]
                passed = pc[base[v] | extra] >= min(3,g.degree(v)+len(incident[v]))
                individually[v] |= internal & passed
                all_ok &= passed
            total += int(weight[all_ok].sum())
            jointly |= all_ok
            if wit is None and all_ok.any():
                wit = tuple(map(int,w[np.flatnonzero(all_ok)[0]]))+ext
        gap = individually.all(axis=0) & ~jointly
        if joint_gap is None and gap.any():
            joint_gap = (outer,bounded,holes,tuple(map(int,w[np.flatnonzero(gap)[0]])),int(gap.sum()))
        old_low = np.ones(len(w), dtype=bool)
        for v in g:
            if g.degree(v)<=3:
                old_low &= pc[base[v]] >= g.degree(v)
        repaired_only += int(jointly.any() and not (jointly & old_low).any())
        rec = (total,outer,bounded,wit)
        if best is None or total < best[0]:
            best = rec
    print("edges",sorted(tuple(sorted(e)) for e in g.edges()),
          "placements by center count",sorted(by_centers.items()),
          "minimum (labeled maps,outer,bounded,witness core then centers)",best,
          "placements requiring some originally deficient low star",repaired_only,
          "first fixed-core individual/joint gap",joint_gap,flush=True)
```
