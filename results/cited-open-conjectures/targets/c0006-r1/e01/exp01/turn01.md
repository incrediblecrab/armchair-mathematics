```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from shutil import which
from pysat.solvers import Glucose4

out = Path(mkdtemp(prefix="ordered413-", dir="."))
print("Artifact directory:", out, " DRAT checker:", which("drat-trim"), flush=True)

def experiment(n, k, ell, seconds):
    vertices = range(1, n + 1)
    edges = list(combinations(vertices, 2))
    eid = {e: i for i, e in enumerate(edges, 1)}
    zig = [i // 2 if i % 2 == 0 else ell - 1 - i // 2 for i in range(ell)]
    blue_pattern = [tuple(sorted(p)) for p in zip(zig, zig[1:])]

    def clauses():
        for t in combinations(vertices, k):
            yield [-eid[a, b] for a, b in zip(t, t[1:])] + [-eid[t[0], t[-1]]]
        for t in combinations(vertices, ell):
            yield [eid[t[a], t[b]] for a, b in blue_pattern]

    prefix = out / f"n{n}-k{k}-l{ell}"
    with Glucose4(with_proof=True) as s:
        for c in clauses():
            s.add_clause(c)
        assert s.nof_vars() == comb(n, 2)
        print((n, k, ell), "bits", len(edges), "cycle/path clauses",
              comb(n, k), comb(n, ell), flush=True)

        # A starting polarity only: no edge is fixed and no symmetry is imposed.
        block = []
        for b in range(2 * k - 1):
            block.extend([b] * (ell // 2 - (b % 2 == 0)))
        assert len(block) == n
        phases = []
        for i, (a, b) in enumerate(edges, 1):
            d = block[b - 1] - block[a - 1]
            phases.append(i if 2 <= d < 2 * k - 2 else -i)
        s.set_phases(phases)
        timer = Timer(seconds, s.interrupt)
        timer.start()
        start = monotonic()
        try:
            result = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        print((n, k, ell), "result", result, "seconds", round(monotonic()-start, 2),
              "stats", s.accum_stats(), flush=True)

        if result is True:
            model = s.get_model()
            red = {edges[v-1] for v in model if v > 0}
            red_cycles = sum(t[::len(t)-1] in red and
                             all(e in red for e in zip(t, t[1:]))
                             for t in combinations(vertices, k))
            def is_blue_path(t):
                rem = list(t)
                walk = []
                while rem:
                    walk.append(rem.pop(0 if len(walk) % 2 == 0 else -1))
                return all(tuple(sorted(e)) not in red for e in zip(walk, walk[1:]))
            blue_paths = sum(map(is_blue_path, combinations(vertices, ell)))
            assert red_cycles == blue_paths == 0
            bits = ''.join('1' if e in red else '0' for e in edges)
            prefix.with_suffix(".bits").write_text(bits + "\n")
            print("Checked red cycles, blue paths:", red_cycles, blue_paths,
                  "\nLexicographic (1-based i,j), 1=red:", bits, flush=True)
        elif result is False:
            proof = s.get_proof()
            prefix.with_suffix(".drat").write_text("\n".join(proof) + "\n")
            with prefix.with_suffix(".cnf").open("w") as f:
                print("p cnf", len(edges), comb(n,k)+comb(n,ell), file=f)
                for c in clauses():
                    print(*c, 0, file=f)
            print("Saved proof lines:", len(proof), "prefix:", prefix,
                  "(not yet independently checked)", flush=True)

experiment(22, 5, 6, 105)
experiment(24, 4, 8, 135)
```
