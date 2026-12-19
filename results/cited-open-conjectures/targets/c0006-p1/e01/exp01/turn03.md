```python
from itertools import combinations
from functools import cache
from pathlib import Path
from multiprocessing import get_context
from time import monotonic
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

# Test an order-independent obstruction for *every* possible Table 27 seed,
# not just the two regenerated models. A surviving blue ell-clique would
# give a blue AP_ell in every order after deletion.
def search(n, h, ell):
    start = monotonic()
    V = range(n)
    pool = IDPool()
    edge = {ij: pool.id() for ij in combinations(V, 2)}
    def e(i, j):
        return edge[min(i, j), max(i, j)]

    # Reflection preserves triangle, nesting, and clique constraints.
    D = {i: pool.id() for i in range((n+1)//2)}
    with Cadical195() as s:
        add = s.add_clause
        def atmost(lits, bound):
            if len(lits) > bound:
                for c in CardEnc.atmost(lits=lits, bound=bound, vpool=pool,
                                        encoding=EncType.seqcounter).clauses:
                    add(c)

        add(list(D.values()))
        for x, y in combinations(D.values(), 2):
            add([-x, -y])
        for i, j, k in combinations(V, 3):
            add([-e(i,j), -e(i,k), -e(j,k)])

        q = {}
        # The exact smaller entries in Table 27 force nesting in sufficiently
        # large intervals of a triangle-free colouring.
        thresholds = {1: 3, 2: 7, 3: 11, 4: 16, 5: 20}
        for t in range(1, h+1):
            for w in range(2*t, n+1):
                for i in range(n-w+1):
                    j = i+w-1
                    clause = [e(i,j)]
                    if t > 1:
                        clause.append(-q[t-1,i+1,j-1])
                    if t < h:
                        a = q[t,i,j] = pool.id()
                        clause.append(a)
                        if w > 2*t:
                            add([-q[t,i+1,j], a])
                            add([-q[t,i,j-1], a])
                        if w >= thresholds.get(t, n+1):
                            add([a])
                    add(clause)

        # Each red neighbourhood is a blue clique, even the neighbourhood
        # of the deleted vertex. At most ell-1 of its vertices may survive.
        for v in V:
            adj_deleted = pool.id()
            for d, z in D.items():
                add([-z, -adj_deleted] + ([e(d,v)] if d != v else []))
            atmost([e(v,w) for w in V if w != v] + [-adj_deleted], ell)

        for midpoint_twice in range(1, 2*n-2):
            diagonal = [-x for (i,j), x in edge.items() if i+j == midpoint_twice]
            atmost(diagonal, h-1)

        def forbid_surviving_clique(S):
            add([D[i] for i in S if i in D] + [e(i,j) for i,j in combinations(S,2)])
        for i in range(n-ell+1):
            forbid_surviving_clique(tuple(range(i, i+ell)))

        rounds = cuts = 0
        while s.solve():
            model = set(s.get_model())
            d, = (i for i in D if D[i] in model)
            R = nx.empty_graph(n)
            R.add_edges_from(ij for ij, x in edge.items() if x in model)
            B = nx.complement(R)
            B.remove_node(d)
            cliques = list(nx.find_cliques(B))
            alpha = max(map(len, cliques))
            rounds += 1
            if alpha < ell:
                @cache
                def nested(i, j):
                    if i >= j:
                        return 0
                    return max(nested(i+1,j), nested(i,j-1),
                               int(not R.has_edge(i,j)) + nested(i+1,j-1))
                tri = sum(nx.triangles(R).values())//3
                assert tri == 0 and nested(0,n-1) < h
                print(dict(status="clique obstruction passed, NOT an AP certificate",
                           n=n, d=d, ell=ell, rounds=rounds, clique_cuts=cuts,
                           red_triangles=tri, max_blue_nesting=nested(0,n-1),
                           surviving_blue_clique_number=alpha,
                           red_graph6=nx.to_graph6_bytes(R, header=False).strip().decode()),
                      flush=True)
                return
            bad = {tuple(sorted(S)) for C in cliques if len(C) >= ell
                   for S in combinations(C, ell)}
            for S in sorted(bad):
                forbid_surviving_clique(S)
            cuts += len(bad)
            if rounds == 1 or rounds % 100 == 0:
                print(dict(n=n, rounds=rounds, clique_cuts=cuts,
                           last_clique_number=alpha, seconds=round(monotonic()-start,1)),
                      flush=True)
        print(dict(status="UNSAT: every legal seed and deletion retains a blue target clique",
                   n=n, h=h, ell=ell, rounds=rounds, clique_cuts=cuts,
                   seconds=round(monotonic()-start,1)), flush=True)

print("Task-local supplement archives:",
      [p.name for p in Path(".").glob("*") if
       ("ord-ram-num" in p.name or "2604.16188" in p.name)], flush=True)
ctx = get_context("fork")
for args in [(24,6,10), (26,7,11)]:
    proc = ctx.Process(target=search, args=args)
    proc.start()
    proc.join(135)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        print(args, "UNKNOWN at time limit; no universal conclusion", flush=True)
    elif proc.exitcode != 0:
        print(args, "worker error", proc.exitcode, flush=True)
```
