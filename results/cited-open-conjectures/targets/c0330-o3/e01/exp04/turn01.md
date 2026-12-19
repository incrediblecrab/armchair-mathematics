```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
import networkx as nx

# Equal two-omission masks. Introduce fresh core labels in order of first use,
# without bounding the core size. Separately count assignments on a labeled K6.
totals = defaultdict(Counter)
shapes = Counter()
for T in nx.nonisomorphic_trees(8):
    dist = dict(nx.all_pairs_shortest_path_length(T))
    diam = nx.diameter(T)
    shapes[diam] += 1
    eq = nx.Graph()
    eq.add_nodes_from(T)
    for x, y in combinations(T, 2):
        if dist[x][y] >= 3:
            eq.add_edge(x, y)  # No common tree neighbor: the two masks must agree.
    groups = sorted(nx.connected_components(eq),
                    key=lambda g: (-len(g), -sum(T.degree(x) for x in g), min(g)))
    index = {x: i for i, g in enumerate(groups) for x in g}
    checks = [set() for _ in groups]
    for x, y in combinations(T, 2):
        if dist[x][y] == 2 and index[x] != index[y]:
            z, = set(T[x]) & set(T[y])
            a, b = sorted((index[x], index[y]))
            c = index[z]
            checks[max(a, b, c)].add((a, b, c))

    masks = []
    def visit(i, used, weight6):
        if i == len(groups):
            totals[diam]["max_support"] = max(totals[diam]["max_support"], used)
            totals[diam][used] += weight6
            return
        for new in range(3):
            fresh = ((1 << new) - 1) << used
            for old in combinations(range(used), 2 - new):
                mask = fresh | sum(1 << v for v in old)
                masks.append(mask)
                ok = True
                for a, b, c in checks[i]:
                    u = masks[a] | masks[b]
                    # At distance 2, distinct masks require s-1 common core
                    # vertices AND their unique common tree neighbor adjacent
                    # to all those vertices.
                    if u.bit_count() > 2 and (u.bit_count() != 3 or masks[c] & ~u):
                        ok = False
                        break
                if ok:
                    ways = comb(6 - used, new) if used + new <= 6 else 0
                    visit(i + 1, used + new, weight6 * ways)
                masks.pop()
    visit(0, 0, 1)

print("diameter, tree shapes, largest support (unbounded core), labeled-K6 counts by support")
for d in sorted(shapes):
    print(d, shapes[d], totals[d]["max_support"],
          {u: totals[d][u] for u in range(2, 7)})
print("edges:", comb(6, 2) + 8*4 + 7, "conjectured:", comb(4, 2) + 4*10 + 10 - 10//10)
```
