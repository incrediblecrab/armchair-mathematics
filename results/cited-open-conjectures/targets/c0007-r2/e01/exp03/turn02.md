```python
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path
from time import monotonic
import tempfile
from pysat.solvers import Solver

out = Path(tempfile.mkdtemp(prefix="ap422b-", dir=".")).resolve()
print("Artifacts:", out, flush=True)

def edge_table(n):
    v = range(1, n + 1)
    edges = list(combinations(v, 2))
    t = [[0] * (n + 1) for _ in range(n + 1)]
    for i, (a, b) in enumerate(edges, 1):
        t[a][b] = t[b][a] = i
    return v, edges, t

def seed():
    # A smaller avoiding block is used only for initial polarities.
    v, edges, t = edge_table(12)
    with Solver(name="g4") as s:
        for a,b,c in combinations(v, 3):
            s.add_clause([-t[a][b], -t[a][c], -t[b][c]])
        for a,b,c,d,e,f in combinations(v, 6):
            s.add_clause([t[a][f], t[b][f], t[b][e], t[c][e], t[c][d]])
        assert s.solve()
        pos = set(s.get_model())
        return {(a,b) for a,b in edges if t[a][b] in pos}

def run(mode):
    n = 25
    v, edges, t = edge_table(n)
    block = seed()
    def preferred(a, b):
        if mode == "direct":
            if b <= 12:
                return (a,b) in block
            if a >= 14:
                return (a-13,b-13) in block
            if b == 13:
                return (a,12) in block
            if a == 13:
                return (1,b-13) in block
            return b-a > 4
        return b-a >= 5

    backend = "cadical195" if mode == "direct" else "g4"
    with Solver(name=backend, with_proof=True) as s:
        if mode == "direct":
            for a,b,c,d,e,f in combinations(v, 6):
                s.add_clause([t[a][f], t[b][f], t[b][e], t[c][e], t[c][d]])
        else:
            # For fixed b,e the entire path-clause rectangle is P OR S,
            # P=(af OR bf), S=(be OR ce OR cd). Split it on a fresh y:
            # every (-y OR S), then every (y OR P). Existentially eliminating
            # y gives exactly the original clauses, with no order assumption.
            fresh = len(edges)
            ns = 0
            for b in range(2, n):
                for e in range(b+3, n):
                    fresh += 1
                    y = fresh
                    for c,d in combinations(range(b+1,e), 2):
                        s.add_clause([-y, t[b][e], t[c][e], t[c][d]])
                        ns += 1
                    for a in range(1,b):
                        for f in range(e+1,n+1):
                            s.add_clause([y, t[a][f], t[b][f]])
                            ns += 1
            print(mode, "path factor clauses", ns, "selectors", fresh-len(edges), flush=True)

        for vs in combinations(v, 5):
            s.add_clause([-t[a][b] for a,b in combinations(vs, 2)])
        s.set_phases([t[a][b] if preferred(a,b) else -t[a][b] for a,b in edges])
        print(mode, backend, "unrestricted solve, no assumptions", flush=True)
        start = monotonic()
        result = s.solve()
        print(mode, "solver result", result, "seconds", round(monotonic()-start, 2),
              s.accum_stats(), flush=True)
        if result:
            pos = set(s.get_model())
            red = {(a,b) for a,b in edges if t[a][b] in pos}
            kc = sum(all(e in red for e in combinations(vs, 2))
                     for vs in combinations(v, 5))
            pc = 0
            for vs in combinations(v, 6):
                w = list(vs)
                p = []
                while w:
                    p.append(w.pop(0))
                    if w:
                        p.append(w.pop())
                pc += all(tuple(sorted(edge)) not in red for edge in zip(p,p[1:]))
            assert kc == pc == 0
            mask = sum(1 << (t[a][b]-1) for a,b in red)
            print(mode, "CHECKED N25 SAT; lex red mask", hex(mask),
                  "red edges", len(red), "red K5", kc, "blue AP6", pc, flush=True)
        else:
            proof = s.get_proof()
            assert proof
            path = out / (mode + ".drat")
            with path.open("w") as f:
                for line in proof:
                    print(line, file=f)
            print(mode, "UNCHECKED proof", path, path.stat().st_size, flush=True)

if __name__ == "__main__":
    ctx = get_context("fork")
    jobs = [(m, ctx.Process(target=run, args=(m,))) for m in ("direct", "factored")]
    deadline = monotonic() + 278
    for _,p in jobs:
        p.start()
    for _,p in jobs:
        p.join(max(0, deadline-monotonic()))
    for m,p in jobs:
        if p.is_alive():
            p.terminate()
            p.join()
            print(m, "wall timeout; no conclusion", flush=True)
        elif p.exitcode:
            print(m, "worker failed", p.exitcode, flush=True)
```
