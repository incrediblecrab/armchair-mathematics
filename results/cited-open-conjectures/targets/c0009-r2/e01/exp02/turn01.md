```python
from collections import Counter
from itertools import combinations, pairwise, product

import numpy as np
from pysat.solvers import Glucose4

n = 27
vertices = range(n)
subsets = np.array(list(combinations(vertices, 6)), dtype=np.int16)
assert subsets.shape == (296010, 6)

alt = (0, 5, 1, 4, 2, 3)
ref = tuple(5 - i for i in alt)
cycle = (0, 1, 2, 3, 4, 5, 0)
interfaces = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))

def test(sizes):
    cuts = np.cumsum((0,) + sizes)
    blocks = [range(int(l), int(r)) for l, r in pairwise(cuts)]

    # -1: fixed blue; 0: fixed red; positive: SAT variable, true = blue.
    edge = np.full((n, n), -1, dtype=np.int16)
    for block in blocks:
        edge[np.ix_(block, block)] = 0
    var = 0
    for i, j in interfaces:
        for u, v in product(blocks[i], blocks[j]):
            var += 1
            edge[u, v] = edge[v, u] = var

    red_clauses = set()
    for path in (alt, ref):
        rows = np.column_stack([edge[subsets[:, i], subsets[:, j]]
                                for i, j in pairwise(path)])
        for row in rows[(rows >= 0).all(axis=1)].tolist():
            red_clauses.add(tuple(sorted(x for x in row if x)))

    trans = np.array(list(product(*blocks)), dtype=np.int16)
    cycle_vars = np.column_stack([edge[trans[:, i], trans[:, j]]
                                  for i, j in pairwise(cycle)])
    assert np.all(cycle_vars > 0)

    with Glucose4() as sat:
        for c in sorted(red_clauses, key=lambda c: (len(c), c)):
            sat.add_clause(c)
        sat.append_formula((-cycle_vars).tolist())
        sat.conf_budget(30000)
        result = sat.solve_limited()
        if result is not True:
            return ("UNSAT" if result is False else "UNKNOWN"), sat.accum_stats()["conflicts"]

        positive = {x for x in sat.get_model() if x > 0}
        blue = np.ones((n, n), dtype=bool)
        for block in blocks:
            blue[np.ix_(block, block)] = False
        for i, j in interfaces:
            for u, v in product(blocks[i], blocks[j]):
                blue[u, v] = blue[v, u] = int(edge[u, v]) in positive

    # Check the expanded coloring on every six-set, not just transversals.
    counts = []
    for order, color in ((alt, False), (ref, False), (cycle, True)):
        hit = np.ones(len(subsets), dtype=bool)
        for i, j in pairwise(order):
            hit &= blue[subsets[:, i], subsets[:, j]] == color
        counts.append(int(hit.sum()))
    assert counts == [0, 0, 0], counts
    print("WITNESS sizes:", sizes, "counts (red alt, red reflected, blue cycle):", counts)
    for i, j in interfaces:
        rows = ["".join("1" if blue[u, v] else "0" for v in blocks[j]) for u in blocks[i]]
        print(f"B{i+1}{j+1} (1=blue):", "/".join(rows))
    return "SAT", None

first = (5, 4, 5, 4, 5, 4)
profiles = [p for p in product(range(1, 6), repeat=6) if sum(p) == n]
assert len(profiles) == 56
profiles.remove(first)
totals = Counter()
unknown = []
for p in [first] + profiles:
    status, conflicts = test(p)
    totals[tuple(sorted(p)), status] += 1
    if p == first:
        print("Starting profile:", p, status, "conflicts:", conflicts, flush=True)
    if status == "UNKNOWN":
        unknown.append(p)
    if status == "SAT":
        break
print("Counts by size multiset and status:", sorted(totals.items()))
print("Untallied profiles:", 56 - sum(totals.values()), "UNKNOWN profiles:", unknown)
```
