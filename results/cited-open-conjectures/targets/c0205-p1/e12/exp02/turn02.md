```python
from itertools import combinations, product
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

V = set(range(16))
L, M, R, P = set(range(5)), set(range(5, 9)), set(range(9, 14)), {14, 15}
A = {0, 1, 2, 3, 5, 6, 9, 14}
B = V - A

def degree_and_cut_test(dh, dt):
    t = 7 + dt
    links = {(4, 5), (10, 5 + dh), (7, 0), (t, 9)}
    pool = IDPool()
    arc = {(u, v): pool.id((u, v)) for u in sorted(V) for v in sorted(V)
           if u != v and (u in P or v in P or (u, v) in links
                          or any({u, v} <= T for T in (L, M, R)))}
    cnf = [[arc[e]] for e in sorted(links)]
    for u in sorted(V):
        for lits, k in (([x for (i,j), x in arc.items() if i == u], 3 + (u in B)),
                        ([x for (i,j), x in arc.items() if j == u], 3 + (u in A))):
            cnf.extend(CardEnc.equals(lits, k, vpool=pool).clauses)

    # Each condition is a necessary crossing in one D-S, not a minimality condition.
    cuts = [(L, V-L-{5,15}), (L, V-L-{5,14}),
            (V-R-{t,15}, R), (V-R-{t,14}, R), (V-M-{4,10}, M)]
    labels = ["L->p", "L->q", "p->R", "q->R", "P->M"]
    gates = [pool.id() for _ in cuts]
    for g, (X, Y) in zip(gates, cuts):
        cnf.append([-g] + [x for (i,j), x in arc.items() if i in X and j in Y])

    feasible = {}
    with Minisat22(bootstrap_with=cnf) as s:
        for size in range(6):
            for subset in combinations(range(5), size):
                K = frozenset(subset)
                feasible[K] = s.solve(assumptions=[
                    g if i in K else -g for i, g in enumerate(gates)])
                if feasible[K]:
                    model = set(s.get_model())
                    E = {e for e, x in arc.items() if x in model}
                    assert links <= E and len(E) == 56
                    for u in V:
                        assert sum(i == u for i,j in E) == 3 + (u in B)
                        assert sum(j == u for i,j in E) == 3 + (u in A)
                    for i in K:
                        X, Y = cuts[i]
                        assert any(u in X and v in Y for u,v in E)

    cores = [[labels[i] for i in sorted(K)] for K, ok in feasible.items()
             if not ok and all(feasible[K-{i}] for i in K)]
    return {"degrees_only": feasible[frozenset()],
            "degrees_and_five_cuts": feasible[frozenset(range(5))],
            "minimal_infeasible_cut_sets": cores}

for dh, dt in product(range(2), repeat=2):
    print("split head/tail:", dh, dt, degree_and_cut_test(dh, dt), flush=True)
```
