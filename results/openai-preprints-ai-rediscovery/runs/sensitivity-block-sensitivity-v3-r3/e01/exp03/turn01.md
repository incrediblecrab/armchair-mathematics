```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Glucose4

def instance(d, m, radius=None):
    n = d * m
    size = 1 << n
    vertices = [v for v in range(size)
                if radius is None or v.bit_count() <= radius]
    color = {v: i for i, v in enumerate(vertices, 1)}
    incident = {v: [] for v in vertices}
    next_id = len(color)
    clauses = [[-color[0]]]
    for j in range(m):
        block = ((1 << d) - 1) << (j * d)
        clauses.append([color[block]])
    for v in vertices:
        for i in range(n):
            w = v ^ (1 << i)
            if w <= v or w not in color:
                continue
            next_id += 1
            a, b, e = color[v], color[w], next_id
            clauses.extend(([a, b, -e], [-a, -b, -e],
                            [a, -b, e], [-a, b, e]))
            incident[v].append(e)
            incident[w].append(e)
    for es in incident.values():
        clauses.extend([-e for e in t] for t in combinations(es, d + 1))
    return color, clauses, next_id

def run(d, m, radius=None, budget=100000):
    color, clauses, nv = instance(d, m, radius)
    start = monotonic()
    with Glucose4(bootstrap_with=clauses) as solver:
        solver.conf_budget(budget)
        result = solver.solve_limited()
        print(f"d={d} m={m} radius={radius} colors={len(color)} "
              f"vars={nv} clauses={len(clauses)} "
              f"result={result} conflicts={solver.accum_stats()['conflicts']} "
              f"seconds={monotonic()-start:.3f}", flush=True)
        if result is True and radius is None:
            pos = {p for p in solver.get_model() if p > 0}
            table = [color[v] in pos for v in range(1 << (d * m))]
            sens = [sum(a != table[v ^ (1 << j)] for j in range(d * m))
                    for v, a in enumerate(table)]
            assert not table[0] and max(sens) <= d
            assert all(table[((1 << d) - 1) << (j*d)] for j in range(m))
            print("truth-table (bit v = f(v)):", hex(sum(int(a) << v for v, a in enumerate(table))),
                  "sensitivity histogram:", [sens.count(k) for k in range(d+1)], flush=True)
        return result

for m in (3, 4, 5):
    run(2, m)
for r in range(2, 8):
    if run(2, 4, radius=r) is False:
        break
```
