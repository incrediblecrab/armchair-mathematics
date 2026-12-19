```python
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import hashlib
import shutil
import subprocess
from pysat.solvers import Glucose4

V = range(1, 22)
edges = list(combinations(V, 2))
x = {edge: n for n, edge in enumerate(edges, 1)}  # positive = blue
seed_red = {(i, j) for i, j in edges if j - i > 6}

def count_copies(red):
    def count(size, walk, want_red):
        total = 0
        for vertices in combinations(V, size):
            path = (vertices[t] for t in walk)
            if all(((min(i, j), max(i, j)) in red) == want_red
                   for i, j in pairwise(path)):
                total += 1
        return total
    return (count(4, (0, 1, 2, 3, 0), True),
            count(7, (0, 6, 1, 5, 2, 4, 3), False))

def clauses():
    for a, b, c, d in combinations(V, 4):
        yield [x[a,b], x[b,c], x[c,d], x[a,d]]
    for a, b, c, d, e, f, g in combinations(V, 7):
        yield [-x[a,g], -x[b,g], -x[b,f], -x[c,f], -x[c,e], -x[d,e]]

baseline = count_copies(seed_red)
assert baseline == (0, 15)
print("seed: red edges, blue edges, (red MC4, blue AP7):",
      len(seed_red), len(edges) - len(seed_red), baseline, flush=True)

with Glucose4(bootstrap_with=clauses(), with_proof=True) as solver:
    print("variables, clauses:", solver.nof_vars(), solver.nof_clauses(), flush=True)
    solver.set_phases([-n if edge in seed_red else n for edge, n in x.items()])
    timer = Timer(215, solver.interrupt)
    timer.daemon = True
    start = monotonic()
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)  # no assumptions
    finally:
        timer.cancel()
        timer.join()
        solver.clear_interrupt()
    print("result (None = unfinished):", result, "seconds:", round(monotonic()-start, 2),
          "stats:", solver.accum_stats(), flush=True)

    if result is True:
        model = set(solver.get_model())
        assert all((n in model) != (-n in model) for n in x.values())
        red = {edge for edge, n in x.items() if -n in model}
        counts = count_copies(red)
        assert counts == (0, 0), counts
        print("red edges (all others blue):", sorted(red))
        print("seed flips blue->red, red->blue:", len(red-seed_red), len(seed_red-red))
        print("independent counts (red MC4, blue AP7):", counts)
    elif result is False:
        out = Path(mkdtemp(prefix="mc4-ap7-21-"))
        cnf, proof = out / "instance.cnf", out / "refutation.drat"
        with cnf.open("w") as f:
            f.write("p cnf 210 122265\n")
            for clause in clauses():
                f.write(" ".join(map(str, clause)) + " 0\n")
        with proof.open("w") as f:
            for line in solver.get_proof():
                f.write(line + "\n")
        for p in (cnf, proof):
            with p.open("rb") as f:
                print(p, "bytes:", p.stat().st_size,
                      "sha256:", hashlib.file_digest(f, "sha256").hexdigest(), flush=True)
        checker = shutil.which("drat-trim")
        if checker:
            try:
                check = subprocess.run([checker, str(cnf), str(proof)], timeout=50,
                                       capture_output=True, text=True)
                print("drat-trim exit:", check.returncode, "output:",
                      (check.stdout + check.stderr)[-1500:])
            except subprocess.TimeoutExpired:
                print("Proof retained; checker timed out.")
        else:
            print("Proof retained; independent check pending.")
```
