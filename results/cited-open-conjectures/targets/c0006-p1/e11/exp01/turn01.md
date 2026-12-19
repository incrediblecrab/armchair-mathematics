```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Occurrence 3*t+j is the j-th vertex of type t, j=0,1,2.
def lt(a, b):
    assert a != b
    if a > b:
        return -lt(b, a)
    return 1 + a * (53 - a) // 2 + b - a - 1

ap = (0, 6, 1, 5, 2, 4, 3)
local_paths = [tuple(s[j] for j in ap) for s in combinations(range(9), 7)]
allowed, forbidden = [], set()
for aa in combinations(range(9), 3):
    for bb in combinations(sorted(set(range(9)) - set(aa)), 3):
        w = tuple(0 if i in aa else 1 if i in bb else 2 for i in range(9))
        p = next((p for p in local_paths
                  if all(abs(w[i] - w[j]) <= 1 for i, j in zip(p, p[1:]))), None)
        if p is None:
            allowed.append(w)
        else:
            ids = [3*t + w[:i].count(t) for i, t in enumerate(w)]
            forbidden.add(tuple(ids[i] for i in sorted(p)))

print("local words tested:", 1680, "allowed:", len(allowed),
      "allowed by (first,last):", sorted(Counter((w[0], w[-1]) for w in allowed).items()),
      flush=True)

# An increasing list of occurrence IDs is forbidden whenever its six
# standard traversal edges are forced blue. No reversed traversal is tested.
clauses = []
for a, b, c in combinations(range(27), 3):
    clauses += [[-lt(a,b), -lt(b,c), lt(a,c)], [lt(a,b), lt(b,c), -lt(a,c)]]
for t in range(9):
    clauses += [[lt(3*t, 3*t+1)], [lt(3*t+1, 3*t+2)]]
clauses += [[lt(a, 2)] for a in range(27) if a != 2]

def block(s):
    return [-lt(a,b) for a,b in zip(s,s[1:])]

for t in range(9):
    for p in sorted(forbidden):
        clauses.append(block(tuple((a + 3*t) % 27 for a in p)))

def forced(a,b):
    return ((a//3 - b//3) % 9) in (0,1,8)

S7 = np.array(list(combinations(range(27), 7)), dtype=np.int8)
S5 = np.array(list(combinations(range(27), 5)), dtype=np.int8)
assert (len(S5),len(S7)) == (80730,888030)
good = set(allowed)

with Solver(name="g4", bootstrap_with=clauses) as sol:
    for iteration in range(201):
        sol.conf_budget(100000)
        result = sol.solve_limited()
        if result is not True:
            print("local projection constraints" if iteration == 0 else "with global path cuts",
                  "UNSAT" if result is False else "UNKNOWN",
                  "orders separated:", iteration, "conflicts:", sol.accum_stats()['conflicts'])
            break

        truth = set(sol.get_model())
        order = sorted(range(27), key=lambda a: sum(lt(b,a) in truth for b in range(27) if b != a))
        w = [a//3 for a in order]
        assert w[-1] == 0 and all(tuple((v-t)%9 for v in w if (v-t)%9 < 3) in good
                                    for t in range(9))
        blue = np.array([[forced(a,b) and a != b for b in order] for a in order])
        hits = np.ones(len(S7), dtype=bool)
        for i,j in zip(ap, ap[1:]):
            hits &= blue[S7[:,i], S7[:,j]]
        where = np.flatnonzero(hits)
        if iteration == 0 or not len(where):
            redhits = np.ones(len(S5), dtype=bool)
            for i in range(5):
                redhits &= ~blue[S5[:,i], S5[:,(i+1)%5]]
            print("word:", ''.join(map(str,w)), "forced AP7:", len(where),
                  "initial red MC5:", int(redhits.sum()), flush=True)
        if not len(where):
            print("Reached edge-flip stage.", flush=True)
            break
        if iteration == 200:
            print("Separation iteration limit; not an exhaustion.")
            break
        for ix in where[::max(1, (len(where)+39)//40)]:
            p = [order[i] for i in S7[ix]]
            for sign in (1,-1):
                for shift in range(9):
                    q = [3*((shift + sign*(a//3)) % 9) + a%3 for a in p]
                    sol.add_clause(block(q))
```
