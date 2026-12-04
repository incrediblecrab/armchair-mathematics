```python
from itertools import combinations_with_replacement
from collections import Counter
from pysat.solvers import Solver

def orbit_sat(widths, support):
    # A vertex lists (row width, Hamming weight) for its nonzero rows.
    mult = Counter(widths)
    types = [(w, a) for w in sorted(mult) for a in range(1, w + 1)]
    vertices = [()]
    for k in range(1, min(support, len(widths)) + 1):
        for v in combinations_with_replacement(types, k):
            if all(c <= mult[w] for w, c in Counter(w for w, a in v).items()):
                vertices.append(v)
    ids = {v: i for i, v in enumerate(vertices, 1)}
    with Solver(name='g4') as sat:
        sat.add_clause([-ids[()]])
        for w, a in types:
            sat.add_clause([ids[((w, a),)] * (1 if w == a else -1)])
        for v in vertices:
            i = ids[v]
            occ = Counter(w for w, a in v)
            edges = Counter()
            if len(v) < support:
                for w, m in mult.items():
                    if occ[w] < m:
                        u = tuple(sorted(v + ((w, 1),)))
                        edges[ids[u]] += (m - occ[w]) * w
            for (w, a), c in Counter(v).items():
                rem = list(v)
                rem.remove((w, a))
                for b, weight in [(a - 1, a), (a + 1, w - a)]:
                    if weight:
                        u = tuple(sorted(rem + ([(w, b)] if b else [])))
                        edges[ids[u]] += c * weight
            # In descending weight order, each first over-budget prefix
            # is inclusion-minimal: its last weight is its smallest.
            items = sorted(edges.items(), key=lambda p: -p[1])
            for sign, budget in [(1, 2), (-1, 6)]:
                def forbid(start, left, clause):
                    for j in range(start, len(items)):
                        u, weight = items[j]
                        new = clause + [-sign * u]
                        if weight > left:
                            sat.add_clause(new)
                        else:
                            forbid(j + 1, left - weight, new)
                forbid(0, budget, [sign * i])
        return sat.solve(), len(vertices)

# Restricting to at most four nonzero rows only drops constraints.
# Thus UNSAT excludes the full symmetric profile; SAT need not extend.
bounds = {}
for w in range(1, 7):
    for m in range(1, 14):
        feasible, size = orbit_sat([w] * m, 4)
        if not feasible:
            bounds[w] = m - 1
            print(f'width {w}: first UNSAT at {m} rows ({size} orbits)')
            break
    else:
        bounds[w] = 13
        print(f'width {w}: truncated tests SAT through 13 rows')

remaining = sum(
    all(m <= bounds[w] for w, m in Counter(ws).items())
    for ws in combinations_with_replacement(range(1, 7), 13)
)
print('13-row profiles surviving these necessary tests:', remaining)
```
