```python
from itertools import combinations, pairwise
from math import comb
from multiprocessing import get_context
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import shutil
from pysat.solvers import Solver

cases = [(5, 6, 22), (4, 8, 24)]
out = Path(mkdtemp(prefix="ord413-"))
checker = shutil.which("drat-trim")
print("artifact directory:", out, "DRAT checker:", checker, flush=True)

def clauses(n, k, ell, edge):
    for v in combinations(range(n), k):
        yield [-edge[a][b] for a, b in pairwise(v)] + [-edge[v[0]][v[-1]]]
    seq = [i // 2 if i % 2 == 0 else ell - 1 - i // 2 for i in range(ell)]
    ranks = [tuple(sorted(p)) for p in pairwise(seq)]
    for v in combinations(range(n), ell):
        yield [edge[v[a]][v[b]] for a, b in ranks]

def run(k, ell, n):
    start = monotonic()
    pairs = list(combinations(range(n), 2))
    edge = [[0] * n for _ in range(n)]
    for e, (a, b) in enumerate(pairs, 1):
        edge[a][b] = edge[b][a] = e
    with Solver(name="cadical195", with_proof=True) as s:
        count = 0
        for c in clauses(n, k, ell, edge):
            s.add_clause(c)
            count += 1
        assert count == comb(n, k) + comb(n, ell)
        # Preferred phases only: every edge remains free.
        q = ell - 1
        s.set_phases([e if q <= b-a < (k-1)*q else -e
                      for e, (a, b) in enumerate(pairs, 1)])
        print((k, ell, n), len(pairs), "variables,", count, "clauses; solving", flush=True)
        ans = s.solve()
        print((k, ell, n), "SAT" if ans else "UNSAT (not yet checked)",
              round(monotonic()-start, 2), "s", s.accum_stats(), flush=True)
        if ans:
            positive = {x for x in s.get_model() if x > 0}
            red = {(a, b) for i, (a, b) in enumerate(pairs, 1) if i in positive}
            cycles = sum(all(p in red for p in pairwise(v)) and (v[0], v[-1]) in red
                         for v in combinations(range(n), k))
            order = {6: (0, 5, 1, 4, 2, 3), 8: (0, 7, 1, 6, 2, 5, 3, 4)}[ell]
            paths = sum(all(tuple(sorted((v[a], v[b]))) not in red for a, b in pairwise(order))
                        for v in combinations(range(n), ell))
            mask = sum(1 << i for i, p in enumerate(pairs) if p in red)
            print("lexicographic edges, bit 0 first, 1=red:", hex(mask),
                  "red MC, blue AP:", cycles, paths, flush=True)
            assert cycles == paths == 0
        else:
            proof = s.get_proof()
            assert proof and "0" in proof
            f = out / f"{n}.drat"
            f.write_text("\n".join(proof) + "\n")
            print("saved proof:", f, len(proof), "lines", flush=True)

ctx = get_context("fork")
deadline = monotonic() + 278
for idx, case in enumerate(cases):
    p = ctx.Process(target=run, args=case)
    p.start()
    p.join(110 if idx == 0 else max(1, deadline-monotonic()))
    if p.is_alive():
        p.terminate()
        p.join()
        print(case, "time limit; no conclusion", flush=True)
    elif p.exitcode:
        print(case, "worker exit code", p.exitcode, flush=True)
```
