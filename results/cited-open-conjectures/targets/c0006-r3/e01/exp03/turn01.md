```python
from itertools import combinations, pairwise
from math import comb
from threading import Timer
from time import monotonic
from tempfile import NamedTemporaryFile
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
n, k, ell = 22, 5, 6
vertices = range(1, n + 1)
edges = list(combinations(vertices, 2))
idx = {e: i for i, e in enumerate(edges, 1)}

cycle = list(pairwise(range(k))) + [(0, k - 1)]
zig = [i // 2 if i % 2 == 0 else ell - 1 - i // 2 for i in range(ell)]
path = [tuple(sorted(e)) for e in pairwise(zig)]

# Independent rank-pair descriptions, with ranks starting at zero.
cycle_check = [(a, b) for a, b in combinations(range(k), 2)
               if b == a + 1 or (a == 0 and b == k - 1)]
path_check = [(a, b) for a, b in combinations(range(ell), 2)
              if a + b in (ell - 1, ell)]
assert sorted(cycle) == cycle_check and sorted(path) == path_check

def clauses(size, pattern, sign):
    for v in combinations(vertices, size):
        yield [sign * idx[v[a], v[b]] for a, b in pattern]

with Glucose4(with_proof=True) as solver:
    for size, pattern, sign in [(k, cycle, -1), (ell, path, 1)]:
        count = 0
        for clause in clauses(size, pattern, sign):
            solver.add_clause(clause)
            count += 1
        assert count == comb(n, size)
        print("clause size/count:", len(pattern), count, flush=True)
    assert solver.nof_vars() == len(edges)
    print("instance (N,k,ell):", (n, k, ell), "variables:", len(edges),
          "blue traversal:", [i + 1 for i in zig], flush=True)

    # Branch preferences only; no assumptions or extra clauses.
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
    print("result:", result, "stats:", solver.accum_stats(), flush=True)
    if result is True:
        model = {abs(lit): int(lit > 0) for lit in solver.get_model()}
        bits = ''.join(str(model[i]) for i in range(1, len(edges) + 1))
        red = {e for e, bit in zip(edges, bits, strict=True) if bit == '1'}
        rc = sum(all((v[a], v[b]) in red for a, b in cycle_check)
                 for v in combinations(vertices, k))
        bp = sum(all((v[a], v[b]) not in red for a, b in path_check)
                 for v in combinations(vertices, ell))
        print("lexicographic edge bits (1=red):", bits)
        print("red MC count:", rc, "blue AP count:", bp)
        assert (rc, bp) == (0, 0)
    elif result is False:
        proof = solver.get_proof()
        assert proof, "UNSAT reported without a trace"

if result is False:
    digest = sha256()
    with NamedTemporaryFile(prefix="mc5-ap6-", suffix=".drat", delete=False) as f:
        for line in proof:
            data = (line + "\n").encode("ascii")
            f.write(data)
            digest.update(data)
        print("proof:", f.name, "SHA256:", digest.hexdigest(), flush=True)

    # Glucose learns RUP clauses. Ignoring deletions is sound for RUP:
    # every retained clause is original or has already been checked.
    with Minisat22() as check:
        for size, pattern, sign in [(k, cycle_check, -1), (ell, path_check, 1)]:
            check.append_formula(clauses(size, pattern, sign))
        additions = 0
        for line in proof:
            fields = line.split()
            if not fields or fields[0] == "d":
                continue
            assert fields[-1] == "0"
            clause = list(map(int, fields[:-1]))
            consistent, _ = check.propagate(assumptions=[-lit for lit in clause])
            if consistent:
                raise RuntimeError(f"Trace addition {additions + 1} not verified by RUP")
            additions += 1
            if not clause:
                print("independently verified empty clause at addition:", additions)
                break
            check.add_clause(clause)
        else:
            raise RuntimeError("No verified empty clause")
```
