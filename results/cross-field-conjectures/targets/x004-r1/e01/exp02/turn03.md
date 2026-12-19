```python
from collections import Counter
from functools import cache, lru_cache
from itertools import permutations, product
import networkx as nx

def audit(m):
    # Same interleavings. Bound the fixed-utility search from above by
    # discarding only moves that cannot be best for any positive rank gaps.
    items = "abcdefg"[:m]
    full = (1 << m) - 1
    bit = {x: 1 << j for j, x in enumerate(items)}
    def project(s, keep):
        return "".join(x for x in s if x in keep)

    ranks = list(map("".join, permutations(items)))
    first = [s for s in ranks if project(s, "abcd") == "dbac"
             and project(s, items[4:]) == items[4:]]
    second = [s for s in ranks if project(s, "abcd") == "bcda"]

    @cache
    def options(s):
        return (s,) + tuple(s[:k] + s[k+1] + s[k] + s[k+2:] for k in range(m-1))

    @lru_cache(maxsize=131072)
    def rr1(a, b):
        rem, won = full, 0
        for turn in range(m):
            r = (a, b)[turn % 2]
            x = next(bit[y] for y in r if bit[y] & rem)
            rem ^= x
            if turn % 2 == 0:
                won |= x
        return won

    @cache
    def true_positions(r, mask):
        return tuple(j for j, x in enumerate(r) if bit[x] & mask)

    @cache
    def strictly_better(p, q):
        # If the sorted true positions of p are all no worse than q's,
        # and some improves, p is strictly better for every consistent v.
        return p != q and all(x <= y for x, y in zip(p, q, strict=True))

    stats, projections, scc_sizes = Counter(), Counter(), Counter()
    example = None
    for truth in product(first, second):
        stack = [truth]
        g = nx.DiGraph()
        g.add_node(truth)
        while stack:
            a, b = s = stack.pop()
            for i, current in enumerate(s):
                opts = options(current)
                bundles = ([rr1(r, b) for r in opts] if i == 0 else
                           [full ^ rr1(a, r) for r in opts])
                ords = [true_positions(truth[i], mask) for mask in bundles]
                for r, p in zip(opts[1:], ords[1:]):
                    if p == ords[0] or any(strictly_better(q, p) for q in ords):
                        continue
                    t = (a, r) if i else (r, b)
                    if t not in g:
                        stack.append(t)
                    g.add_edge(s, t, mover=i+1)

        projs = {project(b, "bcd") for a, b in g}
        projections.update(projs)
        stats["ranking pairs"] += 1
        stats["reachable nodes in envelope"] += len(g)
        stats["edges in envelope"] += g.number_of_edges()
        stats["largest reachable graph"] = max(stats["largest reachable graph"], len(g))
        components = [c for c in nx.strongly_connected_components(g) if len(c) > 1]
        stats["pairs with any nontrivial SCC"] += bool(components)
        mixed = False
        for c in components:
            agents = {i for _, _, i in g.subgraph(c).edges.data("mover")}
            scc_sizes[tuple(sorted(agents)), len(c)] += 1
            if len(agents) == 2:
                mixed = True
                if example is None:
                    example = truth, sorted(c)[:20]
        # With one mover on all internal edges, her fixed true utility would
        # have to increase strictly around a cycle, which is impossible.
        stats["pairs with mixed-mover SCC"] += mixed

    assert stats["ranking pairs"] == {6: 450, 7: 7350}[m]
    print("m =", m, dict(stats))
    print("ranking pairs reaching each projection (upper bound):", dict(sorted(projections.items())))
    print("nontrivial SCC counts by (movers, size):", dict(sorted(scc_sizes.items())))
    print("first mixed SCC (not a certificate):", example, flush=True)

for m in (6, 7):
    audit(m)
```
