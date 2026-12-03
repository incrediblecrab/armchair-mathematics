```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import hashlib
import shutil
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-", dir=".")).resolve()
print("Artifacts:", out, flush=True)

def direct_counts(n, mask):
    red = [[False] * n for _ in range(n)]
    for bit, (i, j) in enumerate(combinations(range(n), 2)):
        red[i][j] = bool((mask >> bit) & 1)
    mc = sum(red[a][b] and red[b][c] and red[c][d] and red[a][d]
             for a, b, c, d in combinations(range(n), 4))
    ap = sum(not (red[a][h] or red[b][h] or red[b][g] or red[c][g]
                  or red[c][f] or red[d][f] or red[d][e])
             for a, b, c, d, e, f, g, h in combinations(range(n), 8))
    return mc, comb(n, 4), ap, comb(n, 8)

hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00
lower = direct_counts(24, hint)
print("24-vertex control (red copies, tuples, blue copies, tuples):", lower, flush=True)
assert lower == (0, 10626, 0, 735471)

n = 25
V = range(1, n + 1)
x = {edge: i for i, edge in enumerate(combinations(V, 2), 1)}
clauses = [[-x[a,b], -x[b,c], -x[c,d], -x[a,d]]
           for a, b, c, d in combinations(V, 4)]
flags = {}
nv = len(x)

# None denotes the false skip term on an interval of exactly t vertices.
# The extension term at t=2 is simply blue(a,b), since its suffix has length 1.
for t in range(2, 9):
    for width in range(t, n + 1):
        for a in range(1, n - width + 2):
            b = a + width - 1
            nv += 1
            f = flags[t,a,b] = nv
            left = t % 2 == 0
            p = None if width == t else flags[(t,a,b-1) if left else (t,a+1,b)]
            q = None if t == 2 else flags[(t-1,a+1,b) if left else (t-1,a,b-1)]
            blue = -x[a,b]
            skip = [] if p is None else [p]
            if p is not None:
                clauses.append([-p, f])
            clauses.append([-blue, f] if q is None else [-blue, -q, f])
            clauses.append([-f, *skip, blue])
            if q is not None:
                clauses.append([-f, *skip, q])
for a in range(1, n - 8 + 2):
    clauses.append([-flags[8,a,n]])

cnf_path = out / "unrestricted.cnf"
with cnf_path.open("w") as fp:
    fp.write(f"p cnf {nv} {len(clauses)}\n")
    for clause in clauses:
        fp.write(" ".join(map(str, clause)) + " 0\n")
print("Unrestricted CNF:", len(x), "edge variables,", len(flags), "flags,",
      len(clauses), "clauses; SHA256", hashlib.file_digest(cnf_path.open("rb"), "sha256").hexdigest(),
      flush=True)

phases = [x[e] if (hint >> i) & 1 else -x[e]
          for i, e in enumerate(combinations(range(1, 25), 2))]
with Glucose4(bootstrap_with=clauses, with_proof=True) as solver:
    solver.set_phases(phases)
    timer = Timer(205, solver.interrupt)
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("Solver:", result, solver.accum_stats(), "elapsed", round(monotonic()-start, 2),
          flush=True)
    if result is True:
        positive = set(v for v in solver.get_model() if v > 0)
        mask = sum(1 << (v-1) for v in x.values() if v in positive)
        counts = direct_counts(n, mask)
        print("25-vertex mask:", hex(mask), "direct counts:", counts, flush=True)
        assert counts == (0, 12650, 0, 1081575)
        (out / "witness.txt").write_text(f"{mask:#x}\n{counts}\n")
    else:
        trace = out / ("refutation.drup" if result is False else "partial.trace")
        solver.prfile.seek(0)
        with trace.open("wb") as fp:
            shutil.copyfileobj(solver.prfile, fp)
        print("Retained", trace.name, trace.stat().st_size, "bytes", flush=True)

if result is False:
    additions = deletions = 0
    empty_checked = False
    # Retaining deleted clauses is sound for RUP: they can only help propagation.
    with Minisat22(bootstrap_with=clauses) as checker, trace.open("rb") as fp:
        root_conflict = False
        for line_num, line in enumerate(fp, 1):
            if line.startswith(b"d "):
                deletions += 1
                continue
            lits = list(map(int, line.split()))
            assert lits and lits.pop() == 0 and all(0 < abs(v) <= nv for v in lits)
            if not root_conflict:
                consistent, _ = checker.propagate(assumptions=[-v for v in lits])
                assert not consistent, f"Non-RUP addition on trace line {line_num}"
                root_conflict = not checker.add_clause(lits, no_return=False)
            additions += 1
            if not lits:
                empty_checked = True
                break
            if additions % 10000 == 0 and monotonic() - start > 275:
                print("Verification incomplete at line", line_num, "; full trace retained.", flush=True)
                break
    if empty_checked:
        with trace.open("rb") as fp:
            digest = hashlib.file_digest(fp, "sha256").hexdigest()
        print("CHECKED through empty clause:", additions, "RUP additions,",
              deletions, "deletions ignored; proof SHA256", digest, flush=True)
    else:
        print("No checked empty clause yet; do not infer an upper bound.", flush=True)
elif result is None:
    print("Time limit: neither SAT nor UNSAT established.", flush=True)
```
