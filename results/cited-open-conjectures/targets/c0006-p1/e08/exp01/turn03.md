```python
from itertools import combinations
from math import comb
from threading import Timer
from pysat.solvers import Glucose4

n = 29
V = range(n)
pairs = list(combinations(V, 2))

# Seed-independent repair cost: sum degree excess over all 406 deletions.
# A surviving vertex of original red degree d loses exactly h red neighbours
# in C(d,h) C(28-d,2-h) deletions. One flip absorbs at most two excess units.
excess = [
    sum(comb(d, h) * comb(28-d, 2-h) * max(0, d-h-18) for h in range(3))
    for d in V
]
assert all(a <= b for a, b in zip(excess, excess[1:]))
assert all(a+c >= 2*b for a, b, c in zip(excess, excess[1:], excess[2:]))
# At least 552 degree units; convexity minimizes the sum at 28*19 + 20.
print("Minimum aggregate degree excess from the degree-sum relaxation:",
      28*excess[19] + excess[20], flush=True)

# Try to certify zero initial survivors without substituting a different
# seed for Table 15. Search for a violation of the universal obstruction:
# an admissible 29-colouring and two deletions with no fully locked MC5.
# Only UNSAT would settle the published seed's count by this route.
var = 0
def new():
    global var
    var += 1
    return var

with Glucose4() as solver:
    add = solver.add_clause
    deleted = [new() for _ in V]
    for i in V:
        add([deleted[j] for j in V if j != i])  # at least two
    for i, j, k in combinations(V, 3):
        add([-deleted[i], -deleted[j], -deleted[k]])

    blue = {e: new() for e in pairs}
    marked = {e: new() for e in pairs}
    kept_blue = {e: new() for e in pairs}
    kept_free = {e: new() for e in pairs}
    for e in pairs:
        i, j = e
        b, m = blue[e], marked[e]
        add([-m, -b])
        add([-m, -deleted[i]])
        add([-m, -deleted[j]])
        add([deleted[i], deleted[j], -b, kept_blue[e]])
        add([deleted[i], deleted[j], m, kept_free[e]])

    for s in combinations(V, 5):
        add([blue[e] for e in combinations(s, 2)])
        a, b, c, d, e = s
        add([-marked[u,v] for u,v in ((a,b),(b,c),(c,d),(d,e),(a,e))])

    # Three alternating-path states: full blue; retained blue; retained with
    # at most one nonblue edge, which must be unmarked. Forbidding the third
    # at length 7 forces every actual lock to be marked. Conversely, marking
    # exactly the locks satisfies this rule in any AP7-free colouring.
    previous = (blue, kept_blue, kept_free)
    for t in range(3, 8):
        current = ({}, {}, {})
        for i, j in pairs:
            if j-i < t-1:
                continue
            e = (i,j)
            for layer in current:
                layer[e] = new()
            inner = ([(h,j) for h in range(i+1, j-(t-2)+1)] if t % 2
                     else [(i,h) for h in range(i+t-2, j)])
            for f in inner:
                add([-blue[e], -previous[0][f], current[0][e]])
                add([-kept_blue[e], -previous[1][f], current[1][e]])
                add([-kept_blue[e], -previous[2][f], current[2][e]])
                add([-kept_free[e], -previous[1][f], current[2][e]])
            if t == 7:
                add([-current[0][e]])
                add([-current[2][e]])
        previous = current

    print("Universal initial-lock query: variables, clauses:",
          solver.nof_vars(), solver.nof_clauses(), flush=True)
    solver.conf_budget(180000)
    timer = Timer(200, solver.interrupt)
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("Universal query:", {False: "UNSAT: all 406 fail for every admissible seed",
                                True: "SAT: universal shortcut fails; not a result for the published seed",
                                None: "UNKNOWN: no seed-specific survivor count"}[result])
    print("Conflicts:", solver.accum_stats()["conflicts"])
```
