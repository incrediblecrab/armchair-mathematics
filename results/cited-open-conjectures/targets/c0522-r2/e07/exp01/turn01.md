```python
from itertools import combinations, combinations_with_replacement
from bisect import bisect_left
from collections import defaultdict
import networkx as nx
import numpy as np

def quota(d):
    return 25 - d - (5*d)//2

# Check the rooted Tutte templates. Merge even components into odd
# components; the endpoints of the deleted edge stay in distinct blocks.
empty_shapes = set()
nonempty_min_common = {}
for u in range(5):
    n = 10-u
    for blocks in combinations_with_replacement(range(1, n+1, 2), u+2):
        if sum(blocks) != n:
            continue
        for a,b in combinations(range(len(blocks)), 2):
            # All cross-block pairs except the hole must be H-edges.
            if any(n-s-int(s == 1 and i in (a,b)) > 7
                   for i,s in enumerate(blocks)):
                continue
            if u == 0:
                empty_shapes.add(blocks)
            else:
                others = [s for i,s in enumerate(blocks) if i not in (a,b)]
                common = sum(others)
                assert common >= 3 or others == [1,1]
                nonempty_min_common[u] = min(
                    common, nonempty_min_common.get(u, 26))
assert empty_shapes == {(3,7), (5,5)}
print("empty shapes:", sorted(empty_shapes),
      "nonempty minimum forced common:", nonempty_min_common)
print("necessary rectangle quotas, degrees 0..7:", [quota(d) for d in range(8)])

# First exclude a 3x7 rectangle ANYWHERE, which covers either orientation
# at a minimum-degree vertex. A={v,w,h}; v,w see the entire seven-set B,
# h misses just b0. R denotes the 16 remaining vertices.
#
# For y in R with c(y)=|N(y) intersect B| < 2, a rectangle is necessary.
# It consists of P subset B and Q subset N(y), with all P-Q edges.
# |P|=2 is impossible: each p already sees v,w, neither usable in Q,
# leaving at most 5 instead of 6 neighbors.
#
# Charge 4 units per such y: 1 per q for |P|=4, 2 per q for |P|=6.
# In R a supporter q must have c(q)>=|P| and has <=7-c(q) R-neighbors.
# Outside R only h (at most one y, 2 units) and b0 (at most one y,
# 1 unit) can support: every other b has only 4 slots beyond A.
def supply37(c):
    return (7-c) * (2 if c >= 6 else 1 if c >= 4 else 0)

checked = live = 0
best = None
for cs in combinations_with_replacement(range(8), 16):
    if sum(cs) > 7*7-20:  # B already sends 20 edges into A
        continue
    checked += 1
    low = bisect_left(cs, 2)
    need = 4*max(low, quota(7)-2)  # two nonneighbors of v are outside R
    supply = 3 + sum(map(supply37, cs))
    slack = supply-need
    if best is None or slack > best[0]:
        best = (slack, cs, need, supply)
    live += int(slack >= 0)
print("3x7: histograms, survivors, best(slack,profile,demand,capacity):",
      checked, live, best)

if live == 0:
    # Now every empty-barrier witness anywhere must be 5x5. Plant one.
    # Take v on a five-shore away from its hole. Three other unpunctured
    # vertices share the five opposite neighbors with v. At most two can
    # be H-adjacent to v, so some nonneighbor has codegree >=5 with v.
    #
    # D=N(v), O=V-(D+v). Enumerate every unlabeled H[D] and every sorted
    # O-codegree profile satisfying this necessary planted condition.
    atlas = nx.graph_atlas_g()
    for d in (5,6,7):
        m = 25-d
        profiles = []
        for cs in combinations_with_replacement(range(d+1), m):
            cost = sum(cs)
            if cs[-1] < 5 or cost > 6*d:
                continue
            low = bisect_left(cs,2)
            two = bisect_left(cs,3)-low
            outside_supply = sum(7-c for c in cs if c >= 4)
            profiles.append((cost,low,two,outside_supply))
        cost,low,two,supply = np.array(profiles,dtype=np.int32).T
        shapes = checked = live = 0
        best = None
        for D in atlas:
            if len(D) != d:
                continue
            shapes += 1
            g = dict(D.degree())
            free = {p:6-g[p] for p in D}  # room for neighbors in O
            ok = cost <= sum(free.values())
            checked += int(ok.sum())
            if not ok.any():
                continue
            # A codegree-two nonempty-barrier witness uses an adjacent
            # pair in D. Count an upper bound on distinct such y in O.
            pair_capacity = sum(min(free[p],free[q]) for p,q in D.edges())
            holes = np.maximum(quota(d),
                               low + np.maximum(0,two-pair_capacity))
            # Each rectangle hole y needs four distinct supporters q in
            # N(y), each having >=4 neighbors in D. A supporter may serve
            # multiple holes, up to its number of neighbors in O.
            inside_supply = sum(free[p] for p in D if g[p] >= 4)
            slack = supply + inside_supply - 4*holes
            best_here = int(slack[ok].max())
            best = best_here if best is None else max(best,best_here)
            live += int((ok & (slack >= 0)).sum())
        print(f"5x5 d={d}: neighborhood shapes={shapes}, "
              f"degree-feasible shape/profile pairs={checked}, "
              f"survivors={live}, maximum support slack={best}")
```
