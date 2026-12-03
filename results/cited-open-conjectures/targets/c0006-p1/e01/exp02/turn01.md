```python
from collections import Counter
from itertools import combinations, pairwise
from math import comb

import numpy as np
from pysat.solvers import Glucose4, Minisat22

N = 26
V = range(N)
E = list(combinations(V, 2))

def copy_counts(red, k, ell):
    A = np.zeros((N, N), dtype=np.int64)
    for i, j in red:
        A[i, j] = 1
    cycles = int((A * np.linalg.matrix_power(A, k - 1)).sum())
    if ell == 4:
        paths = sum(not (A[a,d] or A[b,d] or A[b,c])
                    for a,b,c,d in combinations(V, 4))
    else:
        assert ell == 5
        paths = sum(not (A[a,e] or A[b,e] or A[b,d] or A[c,d])
                    for a,b,c,d,e in combinations(V, 5))
    return cycles, paths

def project(edge, m, pattern, forbid_red):
    # Positive variables mean red; 0 and -1 denote fixed red and blue.
    incompatible = -1 if forbid_red else 0
    sign = -1 if forbid_red else 1
    counts = Counter()
    for t in combinations(V, m):
        clause = []
        for a, b in pattern:
            x = edge[t[a]][t[b]]
            if x == incompatible:
                break
            if x > 0:
                clause.append(sign * x)
        else:
            counts[tuple(sorted(clause))] += 1
    return counts

def violations(counts, true_literals):
    return sum(mult for clause, mult in counts.items()
               if not any(lit in true_literals for lit in clause))

for w in (4, 6):
    boundary = [i for i in V if i < w or i >= N-w]
    free = list(combinations(boundary, 2))
    ids = {e: x for x, e in enumerate(free, 1)}
    assert len(ids) == comb(2*w, 2)

    for k, ell in ((9, 4), (7, 5)):
        base = {e for e in E if ell-1 <= e[1]-e[0] <= 23}
        all_long_red = {e for e in E if e[1]-e[0] >= ell-1}
        assert (base ^ all_long_red) <= ids.keys()
        edge = [[None] * N for _ in V]
        for i,j in E:
            edge[i][j] = edge[j][i] = ids.get((i,j), 0 if (i,j) in base else -1)

        cycle = [(0,k-1), *pairwise(range(k))]
        zigzag = [s//2 if s % 2 == 0 else ell-1-s//2 for s in range(ell)]
        R = project(edge, k, cycle, True)
        B = project(edge, ell, list(pairwise(zigzag)), False)

        def literals(red):
            return {x if e in red else -x for e,x in ids.items()}

        for tag, red in (("baseline", base), ("long-red benchmark", all_long_red)):
            got = copy_counts(red, k, ell)
            assignment = literals(red)
            assert got == (violations(R, assignment), violations(B, assignment))
            if tag == "long-red benchmark":
                assert got == (k+1, 0)
            print((k,ell,w), tag, "(red MC, blue AP) =", got)

        clauses = sorted(R.keys() | B.keys(), key=lambda c: (len(c), c))
        print((k,ell,w), "variables =", len(ids),
              "surviving tuples (MC, AP) =", (sum(R.values()), sum(B.values())),
              "distinct projected clauses (MC, AP) =", (len(R), len(B)), flush=True)
        with Glucose4(bootstrap_with=clauses) as solver:
            solver.set_phases(list(literals(base)))
            sat = solver.solve()
            model = set(solver.get_model()) if sat else None

        if not sat:
            with Minisat22(bootstrap_with=clauses) as second:
                assert second.solve() is False
            print((k,ell,w), "UNSAT (Glucose4 and Minisat22)", flush=True)
        else:
            red = (base - ids.keys()) | {e for e,x in ids.items() if x in model}
            counts = copy_counts(red, k, ell)
            assert counts == (0, 0)
            print((k,ell,w), "SAT; verified (red MC, blue AP) =", counts,
                  "flip these 1-based edges from the baseline:",
                  sorted((i+1,j+1) for i,j in red ^ base), flush=True)
```
