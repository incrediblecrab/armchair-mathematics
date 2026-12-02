```python
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx

V = tuple(range(1, 18))
def tree_connected(I):
    # In a rooted tree, a connected induced set has exactly one top vertex.
    return sum(i // 2 not in I for i in I) == 1

sets = {b: [I for I in combinations(V, b) if tree_connected(I)]
        for b in range(2, 6)}
print("auxiliary-tree sets by size:", {b: len(L) for b, L in sets.items()})

# A witness partition has |L|+|R|=14. Charge |L|-1 to the head
# copy and |R|-1 to the tail copy: total 12 per heavy edge.
# At each copy the charged non-neighbors are disjoint (fragment
# disjointness), so capacity is 17-1-5=11. At a degree-one copy
# capacity is only 10: charge 11 forces the opposite side to be a
# pair {u,w}. In the tail case w can send only to u and the three
# separator vertices, so w is in X. Tail u must also send to w to
# attain outdegree 5, giving it a second heavy arc. Reverse for heads.
#
# Hence each component is a tree (12m <= 11v), with m <= 11-2=9
# by the two leaf deficits. 18 copies and 16 edges give exactly two
# trees, so their edge counts are 7+9 or 8+8. This argument includes
# isolated copies: a singleton would require a 16-edge second tree.
#
# For caps <=5, the large charge is >=8, so no copy pays two large
# charges. In each tree all but one copy pay one, necessarily on
# the edge to their parent when rooted at the sole exception.
for cap in (4, 5):
    counts = Counter()
    shapes = defaultdict(set)
    signatures = defaultdict(set)
    for m in (7, 8, 9):
        for G in nx.nonisomorphic_trees(m + 1):
            for root in G:
                parent = {root: None}
                order = [root]
                kids = {v: [] for v in G}
                for v in order:
                    for w in G[v]:
                        if w != parent[v]:
                            parent[w] = v
                            kids[v].append(w)
                            order.append(w)
                capacity = {v: 11 - (G.degree(v) == 1) for v in G}
                # s[v] is the small charge on v's parent edge.
                # Minimal feasible values suffice to decide feasibility,
                # because increasing s[v] only increases its parent's load.
                s = {}
                for v in reversed(order[1:]):
                    s[v] = max(1, 12 + sum(s[w] for w in kids[v]) - capacity[v])
                if max(s.values()) > cap - 1 or sum(s[w] for w in kids[root]) > capacity[root]:
                    continue
                counts[m] += 1
                def shape(v):
                    return "(" + "".join(sorted(shape(w) for w in kids[v])) + ")"
                shapes[m].add(shape(root))
                # Enumerate all loads, not just the minimum, for survivors.
                for vals in product(*(range(s[v], cap) for v in order[1:])):
                    a = dict(zip(order[1:], vals))
                    if any(sum(a[w] for w in kids[v]) +
                           (0 if v == root else 12 - a[v]) > capacity[v] for v in order):
                        continue
                    def sig(v):
                        return "(" + "".join(sorted(str(a[w]) + sig(w) for w in kids[v])) + ")"
                    signatures[m].add(sig(root))
    print("cap", cap, "feasible roots per unlabelled tree enumeration",
          {m: counts[m] for m in (7, 8, 9)})
    print("component size pairs", [(m, 16-m) for m in (7, 8)
                                   if counts[m] and counts[16-m]])
    print("rooted shape / exact charge signatures",
          {m: (sorted(shapes[m]), sorted(signatures[m])) for m in (7, 8, 9)})
```
