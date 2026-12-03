```python
from itertools import combinations, product
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

V = set(range(16))
L, M, R = set(range(5)), set(range(5, 9)), set(range(9, 14))
p, q = 14, 15
A = {0, 1, 2, 3, 5, 6, 9, p}
B = V - A
deletions = [set(s) for k in range(3) for s in combinations(range(16), k)]
assert len(deletions) == 137

def reach(rows, root, allowed):
    seen, todo = {root}, [root]
    while todo:
        new = (rows[todo.pop()] & allowed) - seen
        seen.update(new)
        todo.extend(new)
    return seen

def search(split_head, split_tail):
    h, t = 5 + split_head, 7 + split_tail
    links = {(4, 5), (10, h), (7, 0), (t, 9)}
    pool = IDPool()
    arc = {(u, v): pool.id(("arc", u, v))
           for u in sorted(V) for v in sorted(V) if u != v and
           (u >= p or v >= p or (u, v) in links or
            any(u in T and v in T for T in (L, M, R)))}
    cnf = [[arc[e]] for e in sorted(links)]
    for u in sorted(V):
        for lits, degree in (([x for (i,j), x in arc.items() if i == u], 3 + (u in B)),
                             ([x for (i,j), x in arc.items() if j == u], 3 + (u in A))):
            cnf.extend(CardEnc.equals(lits, degree, vpool=pool).clauses)

    def cut(X, Y):
        return [x for (i, j), x in arc.items() if i in X and j in Y]

    # Five necessary strong-connectivity clauses, each from an actual deletion pair.
    for pole in (p, q):
        cnf.append(cut(L, V - L - {5, pole}))
        cnf.append(cut(V - R - {t, pole}, R))
    cnf.append(cut(V - M - {4, 10}, M))

    for (u, v), e in arc.items():
        if u not in B or v not in A or (u, v) in links:
            continue
        X, S, Y = [[pool.id() for _ in range(16)] for _ in range(3)]
        cnf.extend([[-e, X[u]], [-e, Y[v]]])
        for i in range(16):
            x, s, y = X[i], S[i], Y[i]
            cnf.extend([[x, s, y], [-x, -s], [-x, -y], [-s, -y]])
        cnf.extend(CardEnc.atmost(S, 2, vpool=pool).clauses)
        for (i, j), f in arc.items():
            if f != e:
                cnf.append([-X[i], -f, -Y[j]])

    with Minisat22(bootstrap_with=cnf) as solver:
        while True:
            left = 60000 - solver.accum_stats()["conflicts"]
            if left <= 0:
                return "UNKNOWN (budget)"
            solver.conf_budget(left)
            result = solver.solve_limited()
            if result is not True:
                return ("UNSAT" if result is False else "UNKNOWN"), solver.accum_stats()["conflicts"]
            model = set(solver.get_model())
            E = {e for e, x in arc.items() if x in model}
            out = [{j for i, j in E if i == u} for u in range(16)]
            inc = [{i for i, j in E if j == u} for u in range(16)]
            assert all((len(out[u]), len(inc[u])) == (3 + (u in B), 3 + (u in A)) for u in V)
            bad = set()
            for S in deletions:
                T = V - S
                for rows, reverse in ((out, False), (inc, True)):
                    X = reach(rows, min(T), T)
                    if X != T:
                        Y = T - X
                        bad.add(tuple(cut(Y, X) if reverse else cut(X, Y)))
            if bad:
                for clause in sorted(bad):
                    solver.add_clause(list(clause))
                continue

            cert = {}
            for u, v in sorted(E):
                out[u].remove(v)
                for S in deletions:
                    if u in S or v in S:
                        continue
                    X = reach(out, u, V - S)
                    if v not in X:
                        Y = V - S - X
                        assert {(i,j) for i,j in E if i in X and j in Y} == {(u,v)}
                        cert[u,v] = (sorted(X), sorted(S))
                        break
                out[u].add(v)
            assert len(cert) == len(E)
            return "HIT", sorted(E), "137/137", cert

for dh, dt in product(range(2), repeat=2):
    print("split head/tail:", dh, dt, search(dh, dt), flush=True)
```
