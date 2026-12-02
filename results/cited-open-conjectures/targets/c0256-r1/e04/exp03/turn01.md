```python
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

R = range(32)
units = range(1, 32, 2)
edges = {
    tuple(sorted({x, y, z, (x+y)%32, (x+z)%32, (y+z)%32, (x+y+z)%32}))
    for x, y, z in combinations_with_replacement(R, 3)
}
cube_clauses = [[-1-i for i in e] for e in edges]

# For u,u,2u selected in the Schur test, a positive middle count
# requires its two neighbors to sum to at most eight.
def cycle_cap(L):
    # All-positive case: sum all L inequalities. Otherwise rotate a zero first.
    dp = {(0, b): b for b in range(9)}
    for _ in range(2, L):
        nxt = {}
        for (a, b), w in dp.items():
            for c in range(9 if b == 0 else 9-a):
                nxt[b, c] = max(nxt.get((b, c), -1), w+c)
        dp = nxt
    return max(4*L, max(dp.values()))

cap = {L: (32//L)*cycle_cap(L) for L in (2, 4, 8, 16, 32)}
print("single repeated-step caps on total odd weight, by quotient order:", cap, flush=True)

def anchored_cap(S, step):
    # The graph joining endpoints distance 2*step when the middle is
    # positive is bipartite (step odd). Threshold counts at t on one
    # side and 9-t on the other, t=1,...,8. One independent subset
    # of the support has size >=ceil(weight/8), hence at least 21.
    # It has no three consecutive selections along step. Its 11 holes
    # therefore have ten gaps of 3 and one of 2. Translation preserves
    # the fiber inequalities, so this one support anchor suffices.
    T = set(R) - {(3*i*step)%32 for i in range(11)}
    adj = np.zeros((32, 32), dtype=np.int8)
    for u, v in combinations_with_replacement(sorted(S), 2):
        s = (u+v)%32
        if s not in S:
            continue
        for r in R:
            if (r+u)%32 in T and (r+v)%32 in T:
                a = (r+s)%32
                adj[r, a] = adj[a, r] = 1
    # Two copies of the count vector. Each matched pair costs at
    # least eight relative to two full fibers; nothing is charged twice.
    matching = maximum_bipartite_matching(csr_matrix(adj), perm_type="column")
    return 4*(64-int(np.count_nonzero(matching >= 0)))

for size in (19, 20):
    target = 321-8*size
    ids = IDPool(start_from=33)
    clauses = cube_clauses + CardEnc.equals(list(range(1, 33)), bound=size, vpool=ids).clauses
    clauses += CardEnc.atleast([i+1 for i in R if i%2 == 0], bound=9, vpool=ids).clauses
    classes, labeled, bounds = Counter(), Counter(), Counter()
    pending = []
    with Solver(name="g4", bootstrap_with=clauses) as sol:
        while sol.solve():
            S = {v-1 for v in sol.get_model() if 1 <= v <= 32}
            assert len(S) == size and not any(all(i in S for i in e) for e in edges)
            orbit = {tuple(sorted(a*i%32 for i in S)) for a in units}
            for image in orbit:
                sol.add_clause([-1-i for i in image])
            steps = sorted(u for u in S if 2*u%32 in S)
            assert steps
            upper = min(cap[32//gcd(u, 32)] for u in steps)
            if upper < target:
                status = "single-step rejection"
            else:
                assert all(u%2 for u in steps)
                upper = min([upper] + [anchored_cap(S, u) for u in steps])
                status = "anchored matching rejection" if upper < target else "pending"
            classes[status] += 1
            labeled[status] += len(orbit)
            bounds[status, upper] += 1
            if status == "pending":
                pending.append(min(orbit))
    print("size", size, "target", target, "orbit counts", dict(classes),
          "labeled counts", dict(labeled), "upper-bound histogram", sorted(bounds.items()),
          "first pending representatives", sorted(pending)[:5], flush=True)
```
