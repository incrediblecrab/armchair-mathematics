```python
from time import monotonic
start = monotonic()

from hashlib import sha256
from itertools import combinations, pairwise
from math import comb
from tempfile import NamedTemporaryFile
from threading import Timer
from pysat.solvers import Glucose4, Minisat22

n, k, ell = 24, 4, 8
V = range(1, n + 1)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges, 1)}

cycle = list(pairwise(range(k))) + [(0, k - 1)]
zig = [i // 2 if i % 2 == 0 else ell - 1 - i // 2 for i in range(ell)]
path = [tuple(sorted(e)) for e in pairwise(zig)]
cycle_check = [(0, 1), (1, 2), (2, 3), (0, 3)]
path_check = [(a, b) for a, b in combinations(range(ell), 2)
              if a + b in (ell - 1, ell)]
assert sorted(cycle) == sorted(cycle_check)
assert sorted(path) == sorted(path_check)
assert [i + 1 for i in zig] == [1, 8, 2, 7, 3, 6, 4, 5]

def clauses(size, pattern, sign):
    for v in combinations(V, size):
        yield [sign * idx[v[a], v[b]] for a, b in pattern]

with Glucose4(with_proof=True) as solver:
    for size, pattern, sign in [(k, cycle, -1), (ell, path, 1)]:
        count = 0
        for clause in clauses(size, pattern, sign):
            solver.add_clause(clause)
            count += 1
        assert count == comb(n, size)
        print("clause size/count:", len(pattern), count, flush=True)
    assert solver.nof_vars() == len(edges) == 276
    print("instance (N,k,ell):", (n, k, ell), "variables:", len(edges),
          "blue traversal:", [i + 1 for i in zig], flush=True)

    # Branch preferences only: no clauses or assumptions fixing any edge.
    solver.set_phases([i if ell - 1 <= b - a < (k - 1) * (ell - 1) else -i
                       for (a, b), i in idx.items()])
    remaining = max(0.01, 299 - (monotonic() - start))
    timer = Timer(remaining, solver.interrupt)
    timer.daemon = True
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("result:", result, "stats:", solver.accum_stats(),
          "elapsed:", round(monotonic() - start, 2), flush=True)

    if result is True:
        model = {abs(lit): lit > 0 for lit in solver.get_model()}
        bits = ''.join('1' if model[i] else '0' for i in range(1, 277))
        print("276 lexicographic edge bits (1=red), in hex, MSB first:",
              f"{int(bits, 2):069x}", flush=True)

        # Direct ordered-subgraph counts, independent of the clause generator.
        red = [[False] * (n + 1) for _ in range(n + 1)]
        for (i, j), bit in zip(edges, bits, strict=True):
            red[i][j] = bit == '1'
        rc = sum(red[a][b] and red[b][c] and red[c][d] and red[a][d]
                 for a, b, c, d in combinations(V, 4))
        bp = sum(not (red[a][h] or red[b][h] or red[b][g] or red[c][g]
                      or red[c][f] or red[d][f] or red[d][e])
                 for a, b, c, d, e, f, g, h in combinations(V, 8))
        print("red MC4 count:", rc, "blue AP8 count:", bp, flush=True)
        assert (rc, bp) == (0, 0)
    elif result is False:
        proof = solver.get_proof()
        assert proof, "UNSAT reported without a trace"

if result is False:
    digest = sha256()
    with NamedTemporaryFile(prefix="mc4-ap8-", suffix=".drat", delete=False) as f:
        for line in proof:
            data = (line + "\n").encode("ascii")
            f.write(data)
            digest.update(data)
        proof_path = f.name
    print("proof:", proof_path, "SHA256:", digest.hexdigest(), flush=True)

    # Use the independent rank descriptions and a different propagation engine.
    # Retaining deleted clauses is sound because each addition is checked by RUP.
    with Minisat22() as check:
        check.append_formula(clauses(k, cycle_check, -1))
        check.append_formula(clauses(ell, path_check, 1))
        additions = 0
        for line in proof:
            fields = line.split()
            if not fields or fields[0] == 'd':
                continue
            assert fields[-1] == '0'
            clause = list(map(int, fields[:-1]))
            consistent, _ = check.propagate(assumptions=[-lit for lit in clause])
            if consistent:
                raise RuntimeError(f"Trace addition {additions + 1} not verified by RUP")
            additions += 1
            if not clause:
                print("independently verified empty clause at addition:", additions,
                      flush=True)
                break
            check.add_clause(clause)
        else:
            raise RuntimeError("No verified empty clause")
```
