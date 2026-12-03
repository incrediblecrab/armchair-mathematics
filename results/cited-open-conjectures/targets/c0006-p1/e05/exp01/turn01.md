```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from hashlib import sha256
from pysat.formula import CNF
from pysat.solvers import Cadical195

n = 22
V = range(n)
edges = list(combinations(V, 2))
b = {e: k for k, e in enumerate(edges, 1)}
cnf = CNF()
for i, j, k in combinations(V, 3):
    cnf.append([b[i, j], b[i, k], b[j, k]])

T = len(edges) + 1
cnf.append([T])
nv = T

def clause(*lits):
    if T not in lits:
        cnf.append([x for x in lits if x != -T])

# For even t, F[t,i,j] is OR_{i<q<=j} A_t(i,q).
# For odd t, it is OR_{i<=p<j} B_t(p,j).
# Only these parities occur in the dependency tree of A_10.
F = {}
for t in range(2, 10):
    for gap in range(t - 1, n):
        for i in range(n - gap):
            j = i + gap
            nv += 1
            z = F[t, i, j] = nv
            if t % 2 == 0:
                u = F.get((t, i, j - 1), -T)
                v = T if t == 2 else F.get((t - 1, i + 1, j), -T)
            else:
                u = F.get((t, i + 1, j), -T)
                v = F.get((t - 1, i, j - 1), -T)
            e = b[i, j]
            # z <=> u OR (e AND v)
            clause(-u, z)
            clause(-e, -v, z)
            clause(-z, u, e)
            clause(-z, u, v)
            if t >= 4:
                clause(-z, F[t - 2, i, j])

for i, j in edges:
    if j - i >= 9:
        clause(-b[i, j], -F[9, i + 1, j])

out = Path(mkdtemp(prefix="mc3-ap10-", dir="."))
cnf.to_file(str(out / "instance.cnf"))
print("CNF:", cnf.nv, "variables,", len(cnf.clauses), "clauses;",
      sha256((out / "instance.cnf").read_bytes()).hexdigest(), flush=True)

start = monotonic()
ans = None
with Cadical195(bootstrap_with=cnf.clauses, with_proof=True) as solver:
    while ans is None and monotonic() - start < 230:
        solver.conf_budget(30000)
        ans = solver.solve_limited()
        print("status", ans, "conflicts", solver.accum_stats()["conflicts"],
              "seconds", round(monotonic() - start, 1), flush=True)
    if ans is True:
        positive = {x for x in solver.get_model() if x > 0}
        mask = sum(1 << k for k, e in enumerate(edges) if b[e] not in positive)
        print("red mask, lex pairs, LSB first:", hex(mask), flush=True)
        (out / "red-mask.txt").write_text(hex(mask) + "\n")
    elif ans is False:
        trace = solver.get_proof()
        assert trace and "0" in (line.strip() for line in trace)
        with (out / "refutation.drat").open("w") as f:
            for line in trace:
                print(line, file=f)
        print("UNSAT trace retained, not yet checked:", out, len(trace), flush=True)

if ans is True:
    # Decode the published mask afresh. No SAT path states are used here.
    red = [[False] * n for _ in V]
    for k, (i, j) in enumerate(combinations(V, 2)):
        red[i][j] = red[j][i] = bool((mask >> k) & 1)
    triangles = sum(red[i][j] and red[i][k] and red[j][k]
                    for i, j, k in combinations(V, 3))
    order = (0, 9, 1, 8, 2, 7, 3, 6, 4, 5)
    path_edges = list(zip(order, order[1:]))
    paths = checked = 0
    for s in combinations(V, 10):
        checked += 1
        paths += all(not red[s[a]][s[c]] for a, c in path_edges)
    print("red edges:", mask.bit_count(), "red triangles:", triangles, "of", 1540,
          "blue ordered AP10:", paths, "of", checked)
    assert (triangles, paths, checked) == (0, 0, 646646)
```
