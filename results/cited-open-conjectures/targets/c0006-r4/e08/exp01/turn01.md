```python
from collections import Counter
from itertools import combinations, pairwise, permutations
from pysat.solvers import Minisat22

V = range(34)
core = (0, 1, 2, 17, 18, 19)
var = {p: i for i, p in enumerate(combinations(V, 2), 1)}

def lt(a, b):
    return var[a, b] if a < b else -var[b, a]

for swaps in (1, 2, 3):
    p = list(range(17))
    for i in (1, 7, 12)[:swaps]:
        p[i], p[i + 1] = p[i + 1], p[i]
    edges = [frozenset((q[i], q[(i + 1) % 17]))
             for q in (list(range(17)), p) for i in range(17)]
    blue = [{j for j in V if i != j and edges[i] & edges[j]} for i in V]

    # Count AP5 copies directly on every ordering of the six occurrences
    # around the first swap, without using the SAT encoding.
    hist = Counter()
    for order in permutations(core):
        copies = sum(e in blue[a] and b in blue[e] and d in blue[b] and c in blue[d]
                     for a, b, c, d, e in combinations(order, 5))
        hist[copies] += 1
    print("swaps:", swaps, "blue pairs:", sum(map(len, blue)) // 2,
          "core nonblue pairs:", [(i, j) for i, j in combinations(core, 2)
                                  if j not in blue[i]],
          "AP5 copies -> number of core orders:", dict(sorted(hist.items())),
          flush=True)

    cnf = []
    for a, b, c in combinations(V, 3):
        x, y, z = lt(a, b), lt(b, c), lt(a, c)
        cnf.extend(([-x, -y, z], [x, y, -z]))

    trans = len(cnf)
    def forbid_paths(path):
        if len(path) == 5:
            a, e, b, d, c = path
            cnf.append([-lt(a, b), -lt(b, c), -lt(c, d), -lt(d, e)])
            return
        for v in blue[path[-1]]:
            if v not in path:
                forbid_paths(path + (v,))

    for v in V:
        forbid_paths((v,))

    # These 6! cases partition all 34! orders; no positions or relative
    # orders are fixed for the other 28 occurrences.
    excluded = 0
    with Minisat22(bootstrap_with=cnf) as solver:
        for order in permutations(core):
            if solver.solve(assumptions=[lt(a, b) for a, b in pairwise(order)]):
                raise AssertionError(("blue-avoiding model", order, solver.get_model()))
            excluded += 1
    print("order variables:", len(var), "transitivity clauses:", trans,
          "blue path clauses:", len(cnf) - trans, "UNSAT cases:", excluded,
          "red cycle cuts needed: 0", flush=True)
```
