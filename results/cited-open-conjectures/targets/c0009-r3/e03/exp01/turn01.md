```python
from itertools import combinations, pairwise
from math import comb
from pysat.solvers import Glucose4, Minisat22

V = range(25)
edges = list(combinations(V, 2))
seed = {(i, j) for i, j in edges if j-i <= 2 or (i, j) == (0, 24)}

def census(red):
    R = [[False]*25 for _ in V]
    for i, j in red:
        R[i][j] = R[j][i] = True
    ordinary, reflected = [], []
    for i, j, k, l in combinations(V, 4):
        if R[i][l] and R[j][k]:
            if R[j][l]:
                ordinary.append((i, j, k, l))
            if R[i][k]:
                reflected.append((i, j, k, l))
    blue = sum(not R[q[0]][q[-1]] and not any(R[u][v] for u, v in pairwise(q))
               for q in combinations(V, 9))
    return ordinary, reflected, blue

def minimal(clauses):
    kept = set()
    for c in sorted(clauses, key=lambda t: (len(t), t)):
        if not any(s in kept for k in range(len(c)) for s in combinations(c, k)):
            kept.add(c)
    return kept

def instance(r):
    ends = set(range(r)) | set(range(25-r, 25))
    free = list(combinations(sorted(ends), 2))
    ids = {e: k for k, e in enumerate(free, 1)}
    # Codes: 0 = frozen blue, -1 = frozen red, positive = red-variable ID.
    X = [[None]*25 for _ in V]
    for e in edges:
        i, j = e
        X[i][j] = ids.get(e, -int(e in seed))
    neg, pos = set(), set()
    for i, j, k, l in combinations(V, 4):
        for middle in (X[j][l], X[i][k]):
            t = (X[i][l], X[j][k], middle)
            if 0 not in t:
                neg.add(tuple(sorted(-x for x in t if x > 0)))
    for q in combinations(V, 9):
        close = X[q[0]][q[-1]]
        if close == -1:
            continue
        t = [X[i][j] for i, j in pairwise(q)]
        if -1 not in t:
            pos.add(tuple(sorted(x for x in (*t, close) if x > 0)))
    a, b = minimal(neg), minimal(pos)
    print("r", r, "variables", len(free), "distinct projected (red,blue)",
          (len(neg), len(pos)), "after subsumption", (len(a), len(b)), flush=True)
    return free, sorted(a | b, key=lambda t: (len(t), t))

def check_rup(cnf, proof):
    # Ignore deletions: retaining proved clauses preserves every RUP implication.
    with Minisat22() as up:
        for c in cnf:
            if not up.add_clause(c, no_return=False):
                return 0
        steps = 0
        for line in [*proof, "0"]:
            words = line.split()
            if words[0] == "d":
                continue
            assert words[-1] == "0"
            c = list(map(int, words[:-1]))
            consistent, _ = up.propagate(assumptions=[-x for x in c])
            assert not consistent, ("non-RUP addition", steps, c)
            steps += 1
            if not c or not up.add_clause(c, no_return=False):
                return steps
    raise AssertionError("proof did not reach contradiction")

o, f, b = census(seed)
print("seed: red edges", len(seed), "ordinary", o, "reflected", f, "blue", b,
      "subsets tested", (comb(25, 4), comb(25, 9)), flush=True)
assert (len(o), len(f), b) == (1, 1, 0)
for r in (4, 5, 6):
    free, cnf = instance(r)
    with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
        if solver.solve():
            model = set(solver.get_model())
            red = (seed - set(free)) | {e for k, e in enumerate(free, 1) if k in model}
            o, f, b = census(red)
            print("SAT r", r, "red edges", len(red), "census", (len(o), len(f), b))
            assert (len(o), len(f), b) == (0, 0, 0)
            print("lower-triangular red masks (hex):",
                  " ".join(format(sum(1 << i for i in range(j) if (i, j) in red), "x")
                           for j in V), flush=True)
            break
        proof = solver.get_proof()
    print("UNSAT r", r, "proof verified by independent unit propagation;",
          "RUP additions used", check_rup(cnf, proof), flush=True)
```
