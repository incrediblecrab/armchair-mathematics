```python
from itertools import accumulate, combinations, pairwise, product
from pysat.solvers import Cadical195

# Refine each of the same four layers into singleton runs. This tests all
# Boolean interfaces at once, including every interval and parity interface.
sizes = (6, 5, 5, 5)
ends = (0, *accumulate(sizes))
layers = [range(i, j) for i, j in pairwise(ends)]
n = ends[-1]
layer = [t for t, size in enumerate(sizes) for _ in range(size)]
var = {}
for i, j in combinations(range(n), 2):
    if layer[j] - layer[i] in (1, 3):
        var[i, j] = len(var) + 1  # True means blue

edge = [[0] * n for _ in range(n)]
for i, j in combinations(range(n), 2):
    # 0: fixed red; -1: fixed blue
    edge[i][j] = edge[j][i] = var.get((i, j), 0 if layer[i] == layer[j] else -1)

p = (0, 6, 1, 5, 2, 4, 3)
patterns = [tuple(pairwise(order)) for order in (p, tuple(6-i for i in p))]
raw = set()
for s in combinations(range(n), 7):
    for pattern in patterns:
        terms = {edge[s[i]][s[j]] for i, j in pattern}
        if -1 not in terms:
            raw.add(tuple(sorted(terms - {0})))
keep = set()
for c in sorted(raw, key=lambda x: (len(x), x)):
    if not any(sub in keep for k in range(len(c)) for sub in combinations(c, k)):
        keep.add(c)

# Forbid exactly the all-blue quadruples. This permits unnecessary red at
# closure, which can always be recolored blue down to the Boolean-product rule.
cycle = [(-edge[i][j], -edge[j][k], -edge[k][l], -edge[i][l])
         for i, j, k, l in product(*layers)]
assert len(var) == 110 and len(cycle) == 750
print("variables, distinct red clauses, inclusion-minimal red clauses, cycle clauses:",
      len(var), len(raw), len(keep), len(cycle), flush=True)
with Cadical195(bootstrap_with=sorted(keep) + cycle) as solver:
    solver.conf_budget(200_000)
    status = solver.solve_limited()
    print("SAT status:", status, "solver statistics:", solver.accum_stats(), flush=True)
    model = set(solver.get_model()) if status is True else None

if model is not None:
    blue = [[False] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        blue[i][j] = blue[j][i] = edge[i][j] == -1 or edge[i][j] in model
    for i, l in product(layers[0], layers[3]):
        forced = any(blue[i][j] and blue[j][k] and blue[k][l]
                     for j, k in product(layers[1], layers[2]))
        assert not (forced and blue[i][l])
        blue[i][l] = blue[l][i] = not forced
    print("Successive blue matrices, rows and columns in vertex order:")
    for a, b in pairwise(layers):
        print(["".join(str(int(blue[i][j])) for j in b) for i in a])
    red_counts = [sum(all(not blue[s[i]][s[j]] for i, j in pattern)
                      for s in combinations(range(n), 7)) for pattern in patterns]
    blue_count = sum(blue[i][j] and blue[j][k] and blue[k][l] and blue[i][l]
                     for i, j, k, l in combinations(range(n), 4))
    print("Direct counts (red identity, red reflection, blue cycle):",
          *red_counts, blue_count)
    assert red_counts == [0, 0] and blue_count == 0
```
