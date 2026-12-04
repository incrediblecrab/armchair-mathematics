```python
from itertools import combinations
from pysat.solvers import Solver

def check(groups, miss_cap):
    edges = [frozenset(e) for G in groups for e in combinations(G, 2)]
    # At a singleton of a triangle, both allowed up-crossings are pinned.
    # Hence every cross-group pair meeting a triangle is false.
    cross = [frozenset((i,j)) for G,H in combinations(groups,2)
             if max(len(G),len(H)) == 3 for i in G for j in H]
    triples = sorted({e | x for e in edges for x in cross if len(e | x) == 3},
                     key=lambda s: tuple(sorted(s)))
    ids = {s:i+1 for i,s in enumerate(triples)}
    clauses = []
    # Each false cross pair has at most two true triples immediately above it.
    for x in cross:
        ns = [ids[s] for s in triples if x < s]
        clauses.extend([[-i for i in A] for A in combinations(ns,3)])
    # Each true pinned edge has two false down-neighbors. Suppose also that
    # at most miss_cap of its up-neighbors are false.
    for e in edges:
        ns = [ids[s] for s in triples if e < s]
        clauses.extend([list(A) for A in combinations(ns,miss_cap+1)])
    with Solver(name='g3', with_proof=True) as solver:
        for c in clauses:
            solver.add_clause(c)
        assert not solver.solve()
        proof = solver.get_proof()

    # Independent RUP replay: ignore deletions, retain every checked clause,
    # and require unit propagation to refute the negation of each addition.
    db = [tuple(c) for c in clauses]
    def rup(clause):
        units = {-x for x in clause}
        if any(-x in units for x in units):
            return True
        while True:
            size = len(units)
            for c in db:
                if any(x in units for x in c):
                    continue
                rem = [x for x in c if -x not in units]
                if not rem:
                    return True
                if len(rem) == 1:
                    units.add(rem[0])
            if len(units) == size:
                return False
    steps = 0
    for line in proof:
        if line.startswith("d "):
            continue
        vals = tuple(map(int,line.split()))
        assert vals[-1] == 0 and rup(vals[:-1]), line
        db.append(vals[:-1])
        steps += 1
    assert () in db
    print(tuple(map(len,groups)), "miss cap", miss_cap, "vars",len(ids),
          "clauses",len(clauses), "checked RUP steps",steps)

nine = [list(range(i,i+3)) for i in (0,3,6)]
thirteen = [list(range(3))] + [[i,i+1] for i in (3,5,7,9,11)]
# At t=2, L<=5/2 implies false-up cap 2 and edge-miss cap 1.
check(thirteen, 1)
# Stronger qualitative row-map tests, independent of weights.
check(nine, 2)
check(thirteen, 2)
```
