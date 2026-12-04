```python
from itertools import combinations, permutations, product
from collections import Counter
from math import prod
import networkx as nx

# Independent benchmark check. With <=8 edges on 10 vertices there must
# be at least two tree components. Each must pass its internal repair test.
def path6(G):
    def extend(v, seen):
        return len(seen) == 6 or any(
            extend(w, seen | {w}) for w in G[v] if w not in seen)
    return any(extend(v, {v}) for v in G)

def saturated_tree(T):
    if path6(T):
        return False
    for a, b in list(nx.non_edges(T)):
        T.add_edge(a, b)
        works = path6(T)
        T.remove_edge(a, b)
        if not works:
            return False
    return True

for n in range(3, 11):
    ts = list(nx.nonisomorphic_trees(n))
    good = [T for T in ts if saturated_tree(T)]
    print("P6 tree order/tested/saturated:", n, len(ts), len(good))
    if n < 10:
        assert not good
    else:
        assert good
        print("9-edge benchmark witness:", sorted(tuple(sorted(e)) for e in good[0].edges()))
# Thus with <=8 edges two tree components have order <=2, and adding
# an edge between them cannot create P6.

# Delta=7. Call degree >=5 high, and let h=4+u be the high count.
# All four omissions are high in EVERY repair. For a root between
# degrees 7 and >=6, exactly u of the six path positions are high.
# Label those high positions 0,...,u-1 in the attachment calculation,
# with the two root endpoints first. Put w=6-u.
#
# A high vertex has <=w+1 low neighbors: if it has at least two, repair
# one of those edges. All u retained highs remain nonisolated, and all
# but one of its low neighbors also remain nonisolated. Only six slots.
# For a root omission adjacent to 0 or 1 the stronger bound is w:
# repair that high-high edge. If it has any low neighbor, it remains
# nonisolated; the other endpoint (degree >=6) also remains nonisolated.

RE = list(combinations(range(4), 2))
profiles = {}
for u in range(2, 7):
    w = 6-u
    counts = Counter()
    viable = []
    for e in range(3):
        for rr in combinations(RE, e):
            dr = [sum(i in edge for edge in rr) for i in range(4)]
            for deficit in product(range(3-e), repeat=4):
                if sum(deficit) + e > 2:
                    continue
                rows = []
                for i in range(4):
                    opts = []
                    for mask in range(1 << u):
                        low = 7 - deficit[i] - dr[i] - mask.bit_count()
                        if 0 <= low <= w+1:
                            opts.append((mask, low))
                    rows.append(opts)
                counts["before"] += prod(map(len, rows))
                rows = [[(mask,l) for mask,l in row if not (mask & 3) or l <= w]
                        for row in rows]
                for attachment in product(*rows):
                    viable.append((rr, deficit, attachment))
    profiles[u] = viable
    print("u/profiles before and after high-high bound:", u, counts["before"], len(viable))
    assert len(viable) == 3  # the three labelled perfect matchings
    assert all(not any(d) and len({i for edge in rr for i in edge}) == 4
               and all(mask == (1 << u)-1 and l == w for mask,l in rows)
               for rr,d,rows in viable)

# Enumerate the actual six-position rooted templates. A restored mask D
# must meet every Hamilton path, and must meet some path only in edge 01.
E = list(combinations(range(6), 2))
def bit(i,j):
    return 1 << E.index(tuple(sorted((i,j))))
paths = {sum(bit(i,j) for i,j in zip(p,p[1:])) for p in permutations(range(6))}
root = bit(0,1)
actions = []
for tail in permutations(range(2,6)):
    p = (0,1) + tail
    actions.append([bit(p[i],p[j]) for i,j in E])

seen = set()
templates = Counter()
budget_survivors = Counter()
degree_survivors = Counter()
for D in range(1 << 15):
    if D in seen or not D & root or not 9 <= D.bit_count() <= 11:
        continue
    ids = [i for i in range(15) if D >> i & 1]
    seen.update(sum(a[i] for i in ids) for a in actions)
    deg = [sum(bool(D & bit(i,j)) for j in range(6) if j != i) for i in range(6)]
    if deg[0] < 3 or deg[1] < 2:
        continue
    if not all(p & D for p in paths) or not any(p & D == root for p in paths):
        continue
    templates[D.bit_count()-1] += 1
    for u in range(2,7):
        for tail in combinations(range(2,6), u-2):
            high = (0,1) + tail
            for rr,d,rows in profiles[u]:
                m = D.bit_count() + 28 - sum(d) - len(rr)
                if m < 37:
                    continue
                budget_survivors[u] += 1
                dh = [deg[v] + sum((mrow >> j) & 1 for mrow,l in rows)
                      for j,v in enumerate(high)]
                if dh[0] == 7 and dh[1] >= 6 and all(5 <= z <= 7 for z in dh):
                    degree_survivors[u] += 1

print("templates by repaired residual size:", sorted(templates.items()))
print("u / improving profile-template pairs / degree-compatible pairs:",
      [(u,budget_survivors[u],degree_survivors[u]) for u in range(2,7)])
assert templates == {8:50, 9:33, 10:5}
assert not degree_survivors
```
