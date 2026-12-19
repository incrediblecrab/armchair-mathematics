```python
from itertools import combinations
from time import monotonic
import numpy as np
from pysat.solvers import Solver, NoSuchSolverError

n = 21
pairs = list(combinations(range(n), 2))
E = np.zeros((n, n), dtype=np.int16)
for e, (i, j) in enumerate(pairs, 1):
    E[i, j] = E[j, i] = e

S = np.array(list(combinations(range(n), 7)), dtype=np.int16)
Q = np.array(list(combinations(range(n), 4)), dtype=np.int16)
p = np.array([0, 6, 1, 5, 2, 4, 3])
orders = (p, 6-p)
P = np.stack([E[S[:, o[:-1]], S[:, o[1:]]] for o in orders])
C = E[Q, Q[:, [1, 2, 3, 0]]]
K = np.stack([E[Q[:, i], Q[:, j]] for i, j in combinations(range(4), 2)], axis=1)
assert P.shape == (2, 116280, 6) and C.shape == (5985, 4)

# Regenerate a Table-10-type seed, without imposing any cycle constraints.
# A[h,i,j,t] means an alternating red path of order >=t in [i,j]
# starting at i (h=0) or j (h=1). Only lower implications are needed.
cnf = (-K).tolist()
A = {}
top = len(pairs)
for w in range(2, n+1):
    for i in range(n-w+1):
        j = i+w-1
        for h in (0, 1):
            si, sj = (i, j-1) if h == 0 else (i+1, j)
            oi, oj = (i+1, j) if h == 0 else (i, j-1)
            for t in range(2, min(w, 7)+1):
                out = []
                if t < 7:
                    top += 1
                    A[h, i, j, t] = top
                    out = [top]
                    if t > 2:
                        cnf.append([-top, A[h, i, j, t-1]])
                if (h, si, sj, t) in A:
                    cnf.append([-A[h, si, sj, t]] + out)
                prev = [] if t == 2 else [-A[1-h, oi, oj, t-1]]
                cnf.append([int(E[i, j])] + prev + out)

def thin(B):
    path_blue = B[P]
    counts = path_blue.sum(axis=2)
    cycles = B[C].all(axis=1)
    cliques = int(B[K].all(axis=1).sum())
    seed_counts = (counts == 0).sum(axis=1).tolist()
    print("seed lex-pair bits (1=blue):", ''.join('1' if x else '0' for x in B[1:]))
    print("seed blue edges, red counts, K4, monotone C4:",
          int(B.sum()), seed_counts, cliques, int(cycles.sum()), flush=True)
    assert seed_counts == [0, 0] and cliques == 0

    protected = np.zeros_like(B)
    protected[P[path_blue & (counts == 1)[:, :, None]]] = True
    blocked = cycles & protected[C].all(axis=1)
    active = np.unique(C[cycles])
    d = np.zeros(len(B), dtype=np.int16)
    d[active] = np.arange(1, len(active)+1)
    print("deletion variables, protected active edges, fully protected cycles:",
          len(active), int(protected[active].sum()), int(blocked.sum()))
    if blocked.any():
        q = int(np.flatnonzero(blocked)[0])
        print("protected cycle:", Q[q].tolist())
        for edge in C[q]:
            h, s = np.argwhere((counts == 1) & (P == edge).any(axis=2))[0]
            print("sole blue edge", pairs[edge-1], "on path", S[s, orders[h]].tolist())

    keep = ~((d[P] == 0) & path_blue).any(axis=2)
    neg = np.unique(np.sort(np.where(path_blue, -d[P], 0)[keep], axis=1), axis=0)
    with Solver(name='g4', bootstrap_with=d[C[cycles]].tolist()) as solver:
        for row in neg:
            solver.add_clause(row[row != 0].tolist())
        sat = solver.solve()
        print("positive clauses, distinct negative clauses, thinning SAT:",
              int(cycles.sum()), len(neg), sat, flush=True)
        if sat:
            deleted = {x for x in solver.get_model() if x > 0}
            F = {ij for e, ij in enumerate(pairs, 1) if B[e] and int(d[e]) not in deleted}
            def blue(i, j):
                return (min(i, j), max(i, j)) in F
            red = [0, 0]
            for s in combinations(range(n), 7):
                for h, order in enumerate(orders):
                    walk = [s[t] for t in order]
                    red[h] += not any(blue(i, j) for i, j in zip(walk, walk[1:]))
            cyc = sum(blue(i,j) and blue(j,k) and blue(k,l) and blue(i,l)
                      for i,j,k,l in combinations(range(n), 4))
            print("thinned lex-pair bits:", ''.join(str(int(ij in F)) for ij in pairs))
            print("independent red forward, red reflected, blue cycle:", *red, cyc)
            assert red == [0, 0] and cyc == 0

print("seed CNF variables, clauses:", top, len(cnf), flush=True)
start = monotonic()
for name, deadline in [('cadical195', 105), ('maplesat', 180), ('g4', 260)]:
    try:
        solver = Solver(name=name, bootstrap_with=cnf)
    except NoSuchSolverError:
        continue
    with solver:
        result = None
        while result is None and monotonic()-start < deadline:
            solver.conf_budget(6000)
            result = solver.solve_limited()
        print(name, "seed status:", result, "conflicts:", solver.accum_stats()['conflicts'],
              "elapsed:", round(monotonic()-start, 2), flush=True)
        if result is True:
            positive = {x for x in solver.get_model() if x > 0}
            thin(np.array([e in positive for e in range(len(pairs)+1)]))
            break
        assert result is not False, "Seed UNSAT contradicts Table 10"
```
