```python
from itertools import combinations
from math import comb
from multiprocessing import get_context
from pathlib import Path
from time import monotonic
import shutil
import tempfile
from pysat.solvers import Glucose4

out = Path(tempfile.mkdtemp(prefix="ap422-", dir=".")).resolve()
print("Artifacts:", out, " DRAT checker:", shutil.which("drat-trim"), flush=True)

def experiment(n, k, ell):
    vertices = range(1, n + 1)
    edges = list(combinations(vertices, 2))
    eid = {e: i for i, e in enumerate(edges, 1)}
    var = [[0] * (n + 1) for _ in range(n + 1)]
    for (a, b), i in eid.items():
        var[a][b] = var[b][a] = i
    order = [i // 2 if i % 2 == 0 else ell - 1 - i // 2 for i in range(ell)]
    steps = list(zip(order, order[1:]))
    start = monotonic()

    with Glucose4(with_proof=True) as solver:
        nc = np = 0
        for subset in combinations(vertices, k):
            solver.add_clause([-eid[e] for e in combinations(subset, 2)])
            nc += 1
        for s in combinations(vertices, ell):
            solver.add_clause([var[s[a]][s[b]] for a, b in steps])
            np += 1
        assert (nc, np) == (comb(n, k), comb(n, ell))
        print(n, "variables", len(edges), "clique clauses", nc, "path clauses", np,
              "path ranks", [i + 1 for i in order], flush=True)

        # Initial preferences only: no assumptions, fixed edges, or symmetry clauses.
        solver.set_phases([i if b - a >= ell - 1 else -i for (a, b), i in eid.items()])
        next_log = monotonic() + 50
        result = None
        while result is None and monotonic() - start < 250:
            solver.conf_budget(1500)
            result = solver.solve_limited()
            if monotonic() >= next_log:
                print(n, "elapsed", round(monotonic() - start), solver.accum_stats(), flush=True)
                next_log = monotonic() + 50
        print(n, "result", {True: "SAT", False: "UNSAT (unchecked)", None: "UNKNOWN"}[result],
              solver.accum_stats(), flush=True)

        if result is True:
            positive = {x for x in solver.get_model() if x > 0}
            red = {e for e, i in eid.items() if i in positive}
            red_cliques = sum(all(e in red for e in combinations(s, 2))
                              for s in combinations(vertices, k))
            blue_paths = 0
            for s in combinations(vertices, ell):
                remaining = list(s)
                walk = []
                while remaining:
                    walk.append(remaining.pop(0))
                    if remaining:
                        walk.append(remaining.pop())
                blue_paths += all(tuple(sorted(e)) not in red for e in zip(walk, walk[1:]))
            assert red_cliques == blue_paths == 0
            mask = sum(1 << (eid[e] - 1) for e in red)
            print(n, "CHECKED SAT; red edges", len(red), "red cliques", red_cliques,
                  "blue ordered paths", blue_paths,
                  "red mask (bit 0 = first edge in lex order)", hex(mask), flush=True)
        elif result is False:
            proof = solver.get_proof()
            if not proof:
                raise RuntimeError(f"N={n}: solver returned no proof")
            dest = out / f"N{n}.drat"
            with dest.open("w") as f:
                for line in proof:
                    print(line, file=f)
            print(n, "proof saved for independent checking:", dest, dest.stat().st_size,
                  "bytes; not yet a certificate", flush=True)

if __name__ == "__main__":
    ctx = get_context("fork")
    jobs = [ctx.Process(target=experiment, args=args) for args in [(22, 3, 10), (25, 5, 6)]]
    deadline = monotonic() + 278
    for p in jobs:
        p.start()
    for p in jobs:
        p.join(max(0, deadline - monotonic()))
    for n, p in zip((22, 25), jobs):
        if p.is_alive():
            p.terminate()
            p.join()
            print(n, "wall timeout; no conclusion", flush=True)
        elif p.exitcode != 0:
            print(n, "worker failed, exit code", p.exitcode, flush=True)
```
