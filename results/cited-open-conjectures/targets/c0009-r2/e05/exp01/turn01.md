```python
from itertools import combinations, pairwise
from math import comb
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

V = range(25)
edges = list(combinations(V, 2))
B = {e: i for i, e in enumerate(edges, 1)}  # positive = blue
F = []
for i, j, k, l in combinations(V, 4):
    F.append([B[i,l], B[j,k], B[j,l]])
    F.append([B[i,l], B[j,k], B[i,k]])
assert len(F) == 2 * comb(25, 4)

# D[t,s,e]: there is an increasing blue path of exactly t edges from s to e.
# Forward implications suffice: actual paths force D; actual reachability is
# a satisfying assignment to the auxiliaries whenever there is no blue cycle.
D = {(1,s,e): x for (s,e), x in B.items()}
nv = len(B)
for t in range(2, 9):
    for s in range(17):
        for e in range(s+t, 17+t):
            nv += 1
            D[t,s,e] = nv
            for u in range(s+t-1, e):
                F.append([-D[t-1,s,u], -B[u,e], nv])
            if t == 8:
                F.append([-nv, -B[s,e]])

def verify(blue, n):
    def isblue(i, j):
        return (min(i,j), max(i,j)) in blue
    direct = reflected = cycles = n4 = n9 = 0
    for i, j, k, l in combinations(range(n), 4):
        n4 += 1
        for direction, path in enumerate(((i,l,j,k), (l,i,k,j))):
            if all(not isblue(a,b) for a,b in pairwise(path)):
                if direction == 0:
                    direct += 1
                else:
                    reflected += 1
    for p in combinations(range(n), 9):
        n9 += 1
        if isblue(p[0], p[-1]) and all(isblue(a,b) for a,b in pairwise(p)):
            cycles += 1
    assert (n4,n9) == (comb(n,4),comb(n,9))
    return n4, direct, reflected, n9, cycles

def replay(base, proof):
    # Keeping deleted clauses is sound for RUP. Do not call solve() in the
    # checker: every addition must follow by unit propagation alone.
    additions = 0
    with Minisat22(bootstrap_with=base) as ck:
        for line in list(proof) + ["0"]:
            tok = line.split()
            if tok[0] == "d":
                continue
            assert tok[-1] == "0"
            c = list(map(int, tok[:-1]))
            consistent, _ = ck.propagate(assumptions=[-x for x in c])
            if consistent:
                raise RuntimeError(f"non-RUP addition {additions+1}: {c}")
            additions += 1
            if not c:
                return additions
            if not ck.add_clause(c, no_return=False):
                # The checked clause caused a root-level propagation conflict.
                return additions
    raise RuntimeError("no checked contradiction")

perimeter = [(3*t,3*t+3) for t in range(8)] + [(0,24)]
reps = [(0,24)] + perimeter[:4]
assert set(perimeter) == set(reps) | {(24-j,24-i) for i,j in reps}
print("K24 lower certificate (quadruples,direct,reflected,nine-sets,cycles):",
      verify({(i,j) for i,j in edges if j < 24 and j-i > 2}, 24), flush=True)
print("K25 variables, base clauses:", nv, len(F), flush=True)

for edge in reps:
    base = [[-B[edge]]] + F
    with Glucose4(bootstrap_with=base, with_proof=True) as solver:
        clock = monotonic()
        timer = Timer(32, solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(edge, {True:"SAT", False:"UNSAT", None:"timeout"}[ans],
              "conflicts", solver.accum_stats()["conflicts"],
              "seconds", round(monotonic()-clock, 2), flush=True)
        if ans is True:
            pos = {x for x in solver.get_model() if x > 0}
            blue = {e for e in edges if B[e] in pos}
            cert = verify(blue, 25)
            print("blue mask (lexicographic pairs, LSB first):",
                  hex(sum(1 << (B[e]-1) for e in blue)), flush=True)
            print("K25 exact certificate:", cert, flush=True)
            assert cert == (12650, 0, 0, 2042975, 0)
            break
        if ans is False:
            proof = solver.get_proof()
    if ans is False:
        print(edge, "RUP additions through checked contradiction:",
              replay(base, proof), flush=True)
```
