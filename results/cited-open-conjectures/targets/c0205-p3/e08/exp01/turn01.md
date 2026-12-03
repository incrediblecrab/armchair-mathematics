```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, groupby
from math import comb, prod
import networkx as nx

# Project each short-unused leaf witness onto its columns and its other rows.
# The pivot is slack column 0. Tight columns 7..10 carry the four matching
# entries; their mixed-zero capacities are 3, versus 2 for columns 11..13.
V = set(range(14))
slack = set(range(7))
tight = V - slack
matched = set(range(7, 11))

def projected(u):
    counts = [0] * 5
    for five in combinations(sorted(tight), 5):
        five = set(five)  # all five nonpivot ones of the slack leaf
        for extra in combinations(sorted(V - five - {0}), u):
            outside = five.union(extra)
            B = V - outside
            assert len(B) == 9 - u and 0 in B
            counts[0] += 1
            # Every nonpivot row is zero on B. No tight row can do this:
            # even a matched tight row needs four ones in slack columns.
            assert len(outside & slack) < 4
            options = list(combinations(sorted(outside), 6))
            for rows in combinations_with_replacement(options, 1 + u):
                counts[1] += 1
                if any(2 + u > 2 + int(c in matched) for c in B & tight):
                    continue
                counts[2] += 1
                if sum(not (set(row) & slack) for row in rows) > 1:
                    continue
                counts[3] += 1
                # Equal nonisolated slack rows cannot have critical heavy
                # entries: in a witness for one copy, add the other row and
                # remove the pivot column to get a forbidden zero rectangle.
                if len(set(rows)) != len(rows):
                    continue
                counts[4] += 1
    return counts

print("leaf u: complements, row multisets, tight-column budgets, <=1 isolate, no twins")
for u in range(3):
    result = projected(u)
    print(u, *result)
    assert result[-1] == 0

def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for rest in compositions(total - i, length - 1):
                yield (i,) + rest

# Canonical colored, vertex-weighted tree: the least rooted encoding at
# a center. Colors are never exchanged when comparing encodings.
def code(adj, centers, colors, weights):
    def rooted(x, parent):
        return (colors[x], weights[x],
                tuple(sorted(rooted(y, x) for y in adj[x] if y != parent)))
    return min(rooted(x, -1) for x in centers)

types = []
seen = set()
for v in range(1, 10):
    trees = [nx.empty_graph(1)] if v == 1 else nx.nonisomorphic_trees(v)
    for G in trees:
        assert set(G) == set(range(v))
        adj = tuple(tuple(G[x]) for x in range(v))
        centers = tuple(nx.center(G))
        dist = nx.single_source_shortest_path_length(G, 0)
        leaves = [x for x in G if len(adj[x]) == 1]
        maxdeg = max(map(len, adj))
        for flip in range(2):
            colors = tuple((dist[x] + flip) % 2 for x in range(v))
            nr = colors.count(0)
            if max(nr, v - nr) > 7:
                continue
            bare = code(adj, centers, colors, (0,) * v)
            if bare in seen:
                continue
            seen.add(bare)
            weighted = {}
            for w in compositions(9 - v, v):
                key = code(adj, centers, colors, w)
                threshold = min((w[x] for x in leaves), default=9)
                weighted[key] = threshold
            nw = len(weighted)
            stages = [1, nw, nw if maxdeg <= 5 else 0]
            stages.extend(sum(t >= j for t in weighted.values()) if maxdeg <= 5 else 0
                          for j in (1, 2, 3))
            types.append((v, nr, stages))

# A forest is a multiset of three components. For m equal bare components
# and t available decorations, there are C(t+m-1,m) decorated multisets.
table = defaultdict(Counter)
by_order = defaultdict(list)
for i, (v, nr, stages) in enumerate(types):
    by_order[v].append(i)
for orders in combinations_with_replacement(range(1, 10), 3):
    if sum(orders) != 14:
        continue
    a, b, c = orders
    assert a != 1 or b != 1  # two isolates would leave a tree of order 12
    for i in by_order[a]:
        for j in by_order[b]:
            if a == b and j < i:
                continue
            for k in by_order[c]:
                if b == c and k < j:
                    continue
                ids = (i, j, k)
                if sum(types[h][1] for h in ids) != 7:
                    continue
                repeat = [(h, len(tuple(run))) for h, run in groupby(ids)]
                for s in range(6):
                    count = prod(comb(types[h][2][s] + m - 1, m) for h, m in repeat)
                    table[orders][s] += count

print("orders: bare, allocated, mixed-diagonal degree budget, leaf u>=1, >=2, >=3")
for orders, row in sorted(table.items()):
    print("+".join(map(str, orders)), *(row[s] for s in range(6)))
totals = [sum(row[s] for row in table.values()) for s in range(6)]
print("TOTAL", *totals)
assert totals[-1] == 0
```
