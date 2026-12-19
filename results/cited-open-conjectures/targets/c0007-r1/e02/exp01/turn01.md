```python
from itertools import combinations
from threading import Timer
from time import monotonic
from math import comb
from shutil import which
from pysat.solvers import Solver

seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800", 16)

def instance(n):
    edges = list(combinations(range(n), 2))
    E = {p: t for t, p in enumerate(edges, 1)}  # positive = blue
    C = [[E[p] for p in combinations(S, 2)] for S in combinations(range(n), 5)]
    L = R = E
    gates = []
    top = len(E)
    for s in range(3, 7):
        LL, RR = {}, {}
        for (i, j), e in E.items():
            if j - i + 1 < s:
                continue
            for D, children in (
                (LL, [R[h, j] for h in range(i+1, j) if (h, j) in R]),
                (RR, [L[i, h] for h in range(i+1, j) if (i, h) in L]),
            ):
                top += 1
                D[i, j] = top
                C.extend(([-top, e], [-top] + children))
                C.extend([top, -e, -v] for v in children)
                gates.append((top, e, children))
        L, R = LL, RR
    C.extend([-v] for v in L.values())
    return edges, E, C, gates

def audit(n, mask):
    red = {p for t, p in enumerate(combinations(range(n), 2)) if mask >> t & 1}
    K = sum(all(p in red for p in combinations(S, 2)) for S in combinations(range(n), 5))
    P = [(a,b,c,d,e,f) for a,b,c,d,e,f in combinations(range(n), 6)
         if not any(p in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))]
    return K, P

def search(n, hint, jobs):
    edges, E, C, gates = instance(n)
    truth = {v: not (hint >> (v-1) & 1) for v in E.values()}
    for v, e, children in gates:
        truth[v] = truth[e] and any(truth[h] for h in children)
    phases = [v if val else -v for v, val in truth.items()]
    print("instance", n, "variables", len(truth), "clauses", len(C), flush=True)
    for label, fixed, seconds in jobs:
        start = monotonic()
        with Solver(name="g4", with_proof=True) as S:
            S.append_formula(C)
            for p, blue in fixed.items():
                S.add_clause([E[p] if blue else -E[p]])
            S.set_phases(phases)
            timer = Timer(seconds, S.interrupt)
            timer.start()
            try:
                ans = S.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                S.clear_interrupt()
            print(label, "fixed", len(fixed), "status", ans, "conflicts",
                  S.accum_stats()["conflicts"], "seconds", round(monotonic()-start, 2), flush=True)
            if ans is True:
                positive = {v for v in S.get_model() if v > 0}
                mask = sum(1 << (v-1) for v in E.values() if v not in positive)
                K, P = audit(n, mask)
                print("AUDIT", n, hex(mask), "red K5", K, "/", comb(n,5),
                      "blue AP6", len(P), "/", comb(n,6), flush=True)
                assert K == len(P) == 0
                return mask
            if ans is False and not fixed:
                proof = S.get_proof()
                print("unrestricted proof records", len(proof), flush=True)
                # Independent RUP replay; ignoring deletions preserves soundness.
                with Solver(name="m22", bootstrap_with=C) as check:
                    def rup(clause):
                        ok, _ = check.propagate(assumptions=[-x for x in clause])
                        return not ok
                    for line in proof:
                        if line.startswith("d"):
                            continue
                        ints = list(map(int, line.split()))
                        assert ints[-1] == 0 and rup(ints[:-1]), ("not RUP", line)
                        check.add_clause(ints[:-1])
                    assert rup([]), "no independently verified root conflict"
                print("CHECKED unrestricted UNSAT", n, flush=True)
                return False
    return None

K, P = audit(25, seed)
assert K == 0 and len(P) == 1
bad = set(P[0])
edges = list(combinations(range(25), 2))
blue = {p: not (seed >> t & 1) for t, p in enumerate(edges)}
print("seed AP6 sorted, 1-based:", tuple(v+1 for v in P[0]))
print("seed blue right-neighbors, offsets by row:",
      [[j-i for j in range(i+1,25) if blue[i,j]] for i in range(25)])
print("external checker:", which("drat-trim"), flush=True)
jobs = [("free edges touching the AP", {p:v for p,v in blue.items() if bad.isdisjoint(p)}, 12)]
for b in (7, 9, 12):
    jobs.append((f"blue bandwidth <= {b}", {p:False for p in edges if p[1]-p[0] > b}, 25))
jobs.append(("unrestricted, seed phases", {}, 95))
model = search(25, seed, jobs)
if model is not None and model is not False:
    edges26 = list(combinations(range(26), 2))
    oldred = {p for t,p in enumerate(edges) if model >> t & 1}
    hint26 = sum(1 << t for t,p in enumerate(edges26) if p in oldred or p[1] == 25)
    search(26, hint26, [("unrestricted 26", {}, 75)])
```
