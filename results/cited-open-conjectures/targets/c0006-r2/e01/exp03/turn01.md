```python
from itertools import combinations
import numpy as np
from pysat.solvers import Minisat22

for k in (8, 9, 10):
    n = 3*k - 2
    V = range(1, n+1)
    edges = list(combinations(V, 2))
    var = {e: i for i, e in enumerate(edges, 1)}  # positive = blue
    ap = [[-var[a,j], -var[b,j], -var[b,c]]
          for a,b,c,j in combinations(V, 4)]

    # Phase hints only; no edge colour is fixed. With one vertex left over
    # after the triples, try forcing the route of a cycle through the triples.
    triples = [tuple(range(a, a+3)) for a in range(1, n, 3)]
    hint = {e for T in triples for e in combinations(T, 2)}
    for i, (T, U) in enumerate(zip(triples, triples[1:])):
        s = T[0] if i == 0 else T[2]
        hint.update((s, u) for u in U[:2])
    hint.update([(2,n), (3,n), (n-1,n)])

    def cycle_edges(t):
        return list(zip(t, t[1:])) + [(t[0], t[-1])]

    cuts = []
    while True:
        phases = hint if cuts else hint - {(n-1,n)}
        with Minisat22(bootstrap_with=ap) as solver:
            m = len(edges)
            solver.add_clause([m, -m])  # declare even unused edge variables
            for t in cuts:
                assert len(t) == k and tuple(sorted(set(t))) == t
                solver.add_clause([var[e] for e in cycle_edges(t)])
            solver.set_phases([v if e in phases else -v for e,v in var.items()])
            assert solver.solve(), "Unexpected UNSAT; not a checked proof"
            model = set(solver.get_model())
        blue = {e for e,v in var.items() if v in model}
        ap_count = sum((a,j) in blue and (b,j) in blue and (b,c) in blue
                       for a,b,c,j in combinations(V, 4))
        assert ap_count == 0

        A = np.zeros((n,n), dtype=np.int64)
        for a,b in edges:
            A[a-1,b-1] = (a,b) not in blue
        # Each entry counts paths on a subset of [n], so is at most 2**28.
        P = [np.eye(n, dtype=np.int64)]
        for _ in range(k-1):
            P.append(P[-1] @ A)
        closed = P[-1] * A
        if not closed.any():
            print(dict(k=k, N=n, blue_edges=len(blue), blue_AP4=ap_count,
                       red_k_vertex_paths=int(P[-1].sum()), red_MCk=int(closed.sum()),
                       differences_from_hint=sorted(blue ^ hint),
                       cycle_clause_tuples=cuts), flush=True)
            break

        x, y = map(int, np.argwhere(closed)[0])
        path = [x+1]
        for remaining in range(k-2, -1, -1):
            x = next(z for z in range(x+1, y+1) if A[x,z] and P[remaining][z,y])
            path.append(x+1)
        t = tuple(path)
        assert t[-1] == y+1 and all(e not in blue for e in cycle_edges(t))
        cuts.append(t)
```
