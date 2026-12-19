```python
import itertools as it
import json
import tempfile
from collections import Counter
from functools import lru_cache

import networkx as nx
import numpy as np

# Work in B(D) plus its diagonal perfect matching. The 7-by-6 high
# block is the heavy tree plus the distinguished diagonal edge for z.
# Removing that edge must recover a tree, so it must lie on the cycle.
def cores():
    seen = set()
    for t in nx.nonisomorphic_trees(13):
        color = nx.bipartite.color(t)
        r = [v for v in t if color[v]]
        c = [v for v in t if not color[v]]
        if len(c) == 7:
            r, c = c, r
        if len(r) != 7:
            continue
        masks = tuple(sum(1 << j for j, v in enumerate(c) if t.has_edge(u, v))
                      for u in r)
        for i, u in enumerate(r):
            for j, v in enumerate(c):
                if masks[i] >> j & 1:
                    continue
                path = nx.shortest_path(t, u, v)
                on = set(path)

                def branch(a, parent):
                    return "(" + "".join(sorted(branch(b, a) for b in t[a]
                                                if b != parent and b not in on)) + ")"

                ring = tuple(branch(a, None) for a in path)
                key = min(s[k:] + s[:k] for s in (ring, ring[::-1])
                          for k in range(len(s)))
                if key in seen:
                    continue
                seen.add(key)
                h = list(masks)
                h[i] |= 1 << j
                cycle = []
                for a, b in zip(path, path[1:] + path[:1]):
                    if a in c:
                        a, b = b, a
                    cycle.append(6*r.index(a) + c.index(b))
                yield tuple(h), tuple(sorted(cycle))

# Low rows: two F endpoints of augmented degree 3 into the high block,
# and three unmatched rows of degree 4. Low columns: 2 of degree 3,
# and 4 of degree 4. The unmatched low rows have only six possible
# neighbors; 3-connectivity forces them to see all six. Likewise the
# four unmatched low columns must see all seven high rows.
@lru_cache(None)
def capacities(ordinary_count, inside, outside):
    # Forbid the selected high vertices ("inside") from meeting a set
    # of low vertices. Return the maximum size of such a set for each
    # budget 0,1,2 on its number of F endpoints.
    def supply(ds, m, n):
        return sum(min(d, n + min(d-1, m)) for d in ds)

    def feasible(m, n):
        # Integral bipartite flow: each high vertex has supply d and
        # can send at most d-1 to the two matched low vertices. For
        # each subset of low sinks check its demand against available
        # supply. Of sinks of each type, overlap with the forbidden set
        # is maximized in the worst cut.
        for a in range(3):
            for b in range(ordinary_count + 1):
                if (3*a + 4*b >
                    supply(outside, a, b) +
                    supply(inside, max(0, a-m), max(0, b-n))):
                    return False
        return True

    ans = []
    best = -100
    for m in range(3):
        for n in range(ordinary_count, -1, -1):
            if feasible(m, n):
                best = max(best, m+n)
                break
        ans.append(best)
    return ans

def subset_table(n):
    return ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.int16)

R, C = subset_table(7), subset_table(6)
sizes = 10 - R.sum(1)[:, None] - C.sum(1)[None, :]
indices = np.arange(42, dtype=np.int16).reshape(7, 6)

@lru_cache(maxsize=8192)
def table(degrees, ordinary_count):
    out = []
    for mask in range(1 << len(degrees)):
        a, b = [], []
        for j, d in enumerate(degrees):
            (a if mask >> j & 1 else b).append(d)
        out.append(capacities(ordinary_count, tuple(sorted(a)), tuple(sorted(b))))
    return np.array(out, dtype=np.int16)

stats, histogram = Counter(), Counter()
with tempfile.NamedTemporaryFile(mode="w", prefix="heavy12_", suffix=".jsonl",
                                 dir=".", delete=False) as f:
    for h, cycle in cores():
        stats["unicyclic cores"] += 1
        g = C[list(h)]
        rd = tuple(map(int, 5-g.sum(1)))
        cd = tuple(map(int, 5-g.sum(0)))
        if min(rd) < 1 or min(cd) < 0 or cd.count(0) > 1:
            continue
        tr = table(rd, 4)
        if tr[0, 0] < 0:
            continue
        crossing = R @ g @ C.T
        ii, jj = np.nonzero((crossing == 1) & (sizes >= 0))
        eid = (R @ (g*indices) @ C.T)[ii, jj]
        need = sizes[ii, jj]
        edges = set(map(int, indices[g.astype(bool)]))
        for exceptional in range(6):
            ds = tuple(d + int(j == exceptional) for j, d in enumerate(cd))
            if min(ds) < 1:
                continue
            tc = table(ds, 3)
            if tc[0, 0] < 0:
                continue
            stats["degree-feasible core/head choices"] += 1
            # A is a set of rows, B a set of columns, |A|+|B|=10.
            # Their high parts cross exactly one core edge. Disjoint
            # choices of matched low indices on opposite sides prevent
            # either fixed F edge from crossing. Smaller low subsets
            # are feasible whenever a larger subset is feasible.
            limit = np.maximum.reduce([tr[ii, m] + tc[jj, 2-m] for m in range(3)])
            possible = set(map(int, np.unique(eid[need <= limit])))
            histogram[len(possible)] += 1
            missing = edges - possible
            good_z = [z for z in cycle if missing <= {z}]
            if good_z:
                stats["surviving core/head choices"] += 1
                stats["surviving marked-edge choices"] += len(good_z)
                print(json.dumps([h, exceptional, good_z]), file=f)
    print("survivor_data", f.name)
print("counts", dict(stats))
print("individually witnessable augmented core edges out of 13",
      sorted(histogram.items()))
```
