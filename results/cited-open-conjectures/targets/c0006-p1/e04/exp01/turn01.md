```python
from itertools import combinations, pairwise
from threading import Timer
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

V = range(1, 22)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges, 1)}
def var(a, b):
    return idx[min(a, b), max(a, b)]

quot = {e: (0x2e471ebd2ff7f7f0bf8 >> i) & 1
        for i, e in enumerate(combinations(range(1, 14), 2))}
doubled = {2, 3, 5, 6, 7, 8, 11, 12}
rank = [0] + [r for r in range(1, 14) for _ in range(1 + (r in doubled))]
seed = {e for e in edges if quot.get((rank[e[0]], rank[e[1]]), 0)}
path = (7, 15, 8, 12, 9, 11, 10)
branches = [var(a, b) for a, b in pairwise(path)]

def audit(red, vertices=V):
    cycles = [(a,b,c,d) for a,b,c,d in combinations(vertices, 4)
              if (a,b) in red and (b,c) in red and (c,d) in red and (a,d) in red]
    paths = [(a,g,b,f,c,e,d) for a,b,c,d,e,f,g in combinations(vertices, 7)
             if (a,g) not in red and (b,g) not in red and (b,f) not in red
             and (c,f) not in red and (c,e) not in red and (d,e) not in red]
    return cycles, paths

assert audit(seed) == ([], [path])
assert audit(seed, [v for v in V if v != 7]) == ([], [])
print("seed (0,1); delete vertex 7: (0,0)", flush=True)
for x in branches:
    c, p = audit(seed | {edges[x-1]})
    print("first flip", edges[x-1], "counts", (len(c), len(p)), flush=True)

F = [[-var(a,b), -var(b,c), -var(c,d), -var(a,d)]
     for a,b,c,d in combinations(V, 4)]
# P[t,i,j]: an alternating blue prefix of t-1 edges can be
# continued by traversing {i,j}, if {i,j} is blue.
P = {(t,i,j): 211 + (t-2)*210 + u for t in range(2,7)
     for u,(i,j) in enumerate(edges)}
for i,j in edges:
    x = var(i,j)
    F.append([-P[6,i,j], x])
    if i+1 == j:
        continue
    for t in range(1,6):
        h,k = (i+1,j) if t % 2 else (i,j-1)
        F.append([x, P[t+1,h,k]] + ([-P[t,i,j]] if t > 1 else []))
    for t in range(2,7):
        h,k = (i+1,j) if t % 2 == 0 else (i,j-1)
        F.append([-P[t,i,j], P[t,h,k]])

def search():
    mismatch = [-idx[e] if e in seed else idx[e] for e in edges]
    radii = (1, 2, 4, 8, 12, 16, 20, 24, 32)
    with ITotalizer(lits=mismatch, ubound=max(radii), top_id=max(P.values())) as total:
        with Glucose4(bootstrap_with=F + total.cnf.clauses) as s:
            s.set_phases([-v for v in mismatch])
            for r in radii:
                row = []
                for b,x in enumerate(branches):
                    assumptions = [-total.rhs[r], x] + [-v for v in branches[:b]]
                    timer = Timer(3.0, s.interrupt)
                    start = monotonic()
                    timer.start()
                    try:
                        ans = s.solve_limited(assumptions=assumptions, expect_interrupt=True)
                    finally:
                        timer.cancel()
                        timer.join()
                        s.clear_interrupt()
                    row.append(("UNSAT" if ans is False else "UNKNOWN" if ans is None else "SAT",
                                round(monotonic()-start, 2)))
                    if ans is True:
                        model = set(s.get_model())
                        red = {e for e in edges if idx[e] in model}
                        c,p = audit(red)
                        assert not c and not p and len(seed ^ red) <= r
                        print("CERTIFICATE branch", b+1, "distance", len(seed ^ red),
                              "flips", sorted(seed ^ red), "counts", (len(c),len(p)),
                              "tuples", (5985,116280), flush=True)
                        return
                print("radius", r, "branches in path order", row, flush=True)
                if all(status == "UNKNOWN" for status,_ in row):
                    break
search()
```
