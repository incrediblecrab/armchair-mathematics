```python
from itertools import combinations
from threading import Timer
from collections import Counter
import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def test(gateways):
    R = set(range(1, 11))                 # a_i has label i
    Z = set(gateways)
    Y = R - Z
    X = {i + 10 for i in Y}
    C, V = X | Z, R | X
    tau = {i: i if i in Z else i + 10 if i in Y else i - 10 for i in V}
    rev = lambda e: (tau[e[1]], tau[e[0]])
    reps = [(i, tau[i + 1]) for i in range(1, 10)] + [(3, tau[3])]
    H = set(reps) | {rev(e) for e in reps}
    assert len(V) == 17 and len(H) == 19 and all(u != v for u, v in H)
    hd = Counter(u for u, v in H)
    print("gateways", gateways, flush=True)

    # Every x has a light fan to all three gateways, and by reversal all
    # three gateways have a light fan into each y. Concatenation gives
    # three internally disjoint x-to-y paths avoiding every heavy arc.
    # Thus a heavy private cut has P disjoint from X or Q disjoint from Y.
    # For the reversal-fixed arc we may choose P disjoint from X.
    e = reps[-1]
    diagnostic = []
    for r in range(1, 11):
        for p in combinations(sorted(R), r):
            P = set(p)
            if e[0] not in P or e[1] in P:
                continue
            B = {v for u, v in H - {e} if u in P and v not in P}
            if len(B) > 2 or e[1] in B:
                continue
            for extra in combinations(sorted(V - P - B - {e[1]}), 2-len(B)):
                S = B | set(extra)
                failures = []
                for i in p:
                    need = 4 - hd[i]
                    capacity = len((Y & (P | S)) - {i})
                    if capacity < need:
                        failures.append((i, need, capacity))
                diagnostic.append((p, sorted(S), failures))
    print("fixed arc", e, "all heavy-compatible (P,S,deficient tail/need/capacity):",
          diagnostic, flush=True)

    pool = IDPool()
    L = {(x, c): pool.id() for x in sorted(X) for c in sorted(C) if x != c}
    A = dict(L)
    A.update({rev(edge): var for edge, var in L.items()})
    assert len(L) == 63 and len(A) == 126 and not H.intersection(A)
    cnf = []

    def exactly(lits, k):
        for t in combinations(lits, k + 1):
            cnf.append([-b for b in t])
        for t in combinations(lits, len(lits) - k + 1):
            cnf.append(list(t))

    for x in sorted(X):
        exactly([b for (u, v), b in L.items() if u == x], 3)
    for c in sorted(C):
        exactly([b for (u, v), b in L.items() if v == c], 4 - hd[tau[c]])

    # All 127 light fan inequalities: the external neighbors of a
    # nonempty U in X cannot be covered by any two vertices of C-U.
    for r in range(1, 8):
        for t in combinations(sorted(X), r):
            U = set(t)
            for pair in combinations(sorted(C - U), 2):
                allowed = C - U - set(pair)
                cnf.append([b for (x, c), b in L.items() if x in U and c in allowed])

    for e in reps:
        p = {i: pool.id() for i in sorted(V)}
        s = {i: pool.id() for i in sorted(V)}
        q = {i: pool.id() for i in sorted(V)}
        for i in sorted(V):
            exactly([p[i], s[i], q[i]], 1)
        exactly(list(s.values()), 2)
        cnf.extend([[p[e[0]]], [q[e[1]]]])
        for u, v in sorted(H - {e}):
            cnf.append([-p[u], -q[v]])
        for (u, v), b in A.items():
            cnf.append([-b, -p[u], -q[v]])
        side = pool.id()
        cnf.extend([[-side, -p[x]] for x in sorted(X)])
        cnf.extend([[side, -q[y]] for y in sorted(Y)])
        if rev(e) == e:
            cnf.append([side])

    deletions = [set(t) for r in range(3) for t in combinations(sorted(V), r)]
    assert len(deletions) == 154
    with Minisat22(bootstrap_with=cnf) as solver:
        solver.conf_budget(100000)
        timer = Timer(65, solver.interrupt)
        timer.start()
        rounds = cuts = 0
        try:
            while True:
                result = solver.solve_limited(expect_interrupt=True)
                if result is not True:
                    print("SAT status:", "UNSAT" if result is False else "UNKNOWN",
                          "models:", rounds, "connectivity cuts:", cuts, flush=True)
                    break
                rounds += 1
                model = set(solver.get_model())
                edges = H | {e for e, b in A.items() if b in model}
                G = nx.DiGraph()
                G.add_nodes_from(V)
                G.add_edges_from(edges)
                bad = set()
                for S in deletions:
                    alive = V - S
                    Gs = G.subgraph(alive)
                    for i in sorted(alive):
                        P = {i} | nx.descendants(Gs, i)
                        Q = alive - P
                        if Q:
                            assert not any(u in P and v in Q for u, v in H)
                            bad.add(tuple(sorted({b for (u, v), b in A.items()
                                                  if u in P and v in Q})))
                            break
                if bad:
                    for clause in sorted(bad):
                        solver.add_clause(list(clause))
                    cuts += len(bad)
                    continue
                degrees = Counter((G.in_degree(i), G.out_degree(i)) for i in V)
                assert degrees == {(4, 3): 7, (3, 4): 7, (4, 4): 3}
                cert = []
                for u, v in sorted(edges):
                    G.remove_edge(u, v)
                    for S in deletions:
                        if u in S or v in S:
                            continue
                        P = {u} | nx.descendants(G.subgraph(V - S), u)
                        if v not in P:
                            cert.append(((u, v), sorted(S), sorted(P)))
                            break
                    else:
                        raise AssertionError(("noncritical arc", u, v))
                    G.add_edge(u, v)
                print("HIT: all 154 deletions strong; degrees (in,out):", degrees,
                      "\narcs:", sorted(edges), "\ncertificates (arc,S,P):", cert, flush=True)
                break
        finally:
            timer.cancel()
            timer.join()

for placement in [(2, 5, 8), (2, 5, 6), (4, 5, 6)]:
    test(placement)
```
