```python
from itertools import combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

def search():
    # Classes are numbered around the RED cycle: equal or consecutive
    # classes are red, and classes at distance two are blue.
    alt = (0, 8, 1, 7, 2, 6, 3, 5, 4)
    paths = (alt, tuple(8-i for i in alt))
    s12 = np.array(list(combinations(range(12), 9)), dtype=np.intp)
    powers = np.array([3**i for i in range(9)], dtype=np.int32)
    digits = (np.arange(3**9)[:, None] // powers) % 3
    # In a triple of consecutive classes 0,1,2, only 0--2 is blue.
    bad9 = np.zeros(3**9, dtype=bool)
    for p in paths:
        bad9 |= (np.abs(digits[:, p[:-1]] - digits[:, p[1:]]) != 2).all(axis=1)

    words = []
    for a in combinations(range(12), 4):
        rem = sorted(set(range(12)) - set(a))
        for b in combinations(rem, 4):
            w = [2]*12
            for i in a:
                w[i] = 0
            for i in b:
                w[i] = 1
            words.append(w)
    words = np.array(words, dtype=np.int8)
    local_blocks = set()
    good = 0
    for start in range(0, len(words), 256):
        block = words[start:start+256]
        sub = block[:, s12]
        hit = bad9[sub @ powers]
        good += int((~hit.any(axis=1)).sum())
        # Prefer a witness needing few cross-class comparisons.
        cost = np.where(hit, (sub[:, :, 1:] != sub[:, :, :-1]).sum(axis=2), 99)
        for k in np.flatnonzero(hit.any(axis=1)):
            seen = [0]*3
            labels = []
            for c in block[k].tolist():
                labels.append(4*c + seen[c])
                seen[c] += 1
            q = [labels[i] for i in s12[cost[k].argmin()]]
            local_blocks.add(tuple(sorted((u,v) for u,v in zip(q, q[1:])
                                          if u//4 != v//4)))
    print("Three consecutive red classes: projected orders", len(words),
          "avoiding", good, "distinct witness clauses", len(local_blocks), flush=True)

    pairs = list(combinations(range(20), 2))
    var = {p:i+1 for i,p in enumerate(pairs)}
    def lt(i,j):
        return var[i,j] if i<j else -var[j,i]
    clauses = []
    for i,j,k in combinations(range(20), 3):
        clauses.extend(([-lt(i,j), -lt(j,k), lt(i,k)],
                        [lt(i,j), lt(j,k), -lt(i,k)]))
    for c in range(5):
        clauses.extend([[lt(4*c+i,4*c+i+1)] for i in range(3)])
    # Dihedral symmetry on classes: first vertex in class 0,
    # first copy of class 1 before first copy of class 4.
    clauses.extend([[lt(0,i)] for i in range(1,20)])
    clauses.append([lt(4,16)])
    for c in range(5):
        for clause in sorted(local_blocks):
            clauses.append([-lt((u+4*c)%20, (v+4*c)%20) for u,v in clause])
    print("Initial total-order CNF:", len(var), "variables,", len(clauses), "clauses", flush=True)

    s20 = np.array(list(combinations(range(20),9)), dtype=np.intp)
    red = np.array([[i != j and (i//4-j//4)%5 in (0,1,4)
                     for j in range(20)] for i in range(20)])
    assert sum(not red[i,j] and not red[i,k] and not red[j,k]
               for i,j,k in combinations(range(20),3)) == 0
    added = set()
    t = monotonic()
    models = 0
    with Glucose4(bootstrap_with=clauses) as solver:
        while monotonic()-t < 230:
            solver.conf_budget(18000)
            sat = solver.solve_limited()
            if sat is None:
                continue
            if not sat:
                print("ORDER SEARCH UNSAT; intermediate models", models,
                      "additional nine-subset clauses", len(added),
                      "solver statistics", solver.accum_stats(), flush=True)
                return
            model = set(solver.get_model())
            order = sorted(range(20), key=lambda i: sum(lt(j,i) in model
                           for j in range(20) if j!=i))
            assert all(lt(i,j) in model for i,j in combinations(order,2))
            r = red[np.ix_(order,order)]
            hits = []
            for p in paths:
                h = np.ones(len(s20), dtype=bool)
                for i,j in zip(p,p[1:]):
                    h &= r[s20[:,i],s20[:,j]]
                hits.append(h)
            models += 1
            bad = np.flatnonzero(hits[0] | hits[1])
            if not len(bad):
                triangles = sum(not r[i,j] and not r[i,k] and not r[j,k]
                                for i,j,k in combinations(range(20),3))
                print("COUNTEREXAMPLE class word:", "".join(str(i//4) for i in order))
                print("Blue triangles among 1140 triples:", triangles,
                      "red P9 orientation counts among", len(s20), "nine-subsets:",
                      [int(h.sum()) for h in hits])
                print("Red lower-triangular masks:",
                      " ".join(format(sum(1<<i for i in range(j) if r[i,j]), "x")
                               for j in range(20)))
                return
            # A clause forbids this relative order, not just this permutation.
            # Add its class rotations as well; they preserve all red edges.
            for k in bad[::max(1,(len(bad)+159)//160)]:
                q = [order[i] for i in s20[k]]
                edges = [(u,v) for u,v in zip(q,q[1:]) if u//4!=v//4]
                for shift in range(0,20,4):
                    cl = tuple(sorted(-lt((u+shift)%20,(v+shift)%20) for u,v in edges))
                    if cl not in added:
                        solver.add_clause(cl)
                        added.add(cl)
            if models <= 3 or models % 100 == 0:
                print("model", models, "red P9 orientation counts",
                      [int(h.sum()) for h in hits], "learned", len(added), flush=True)
        print("ORDER SEARCH OPEN; models", models, "additional clauses", len(added),
              "solver statistics", solver.accum_stats(), flush=True)

search()
```
