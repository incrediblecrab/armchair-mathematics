```python
from itertools import permutations, combinations, product, chain
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import ITotalizer

orders = [(0,) + p for p in permutations(range(1, 5)) if p[0] < p[-1]]
order_id = {p: i for i, p in enumerate(orders)}

def normalize(q):
    i = q.index(0)
    q = q[i:] + q[:i]
    return min(q, q[:1] + q[:0:-1])

def skeleton(a, b, c):
    mult = {(0,1): a, (2,3): a, (0,2): b, (1,3): b, (0,3): c, (1,2): c}
    edges = [(u,v,k) for (u,v), m in sorted(mult.items()) for k in range(m)]
    inc = [[e for e, (u,v,k) in enumerate(edges) if i in (u,v)] for i in range(4)]
    assert all(len(row) == 5 for row in inc)
    return edges, inc

def actions(edges, inc):
    eid = {e:i for i,e in enumerate(edges)}
    def action(p, emap):
        rows = [None] * 4
        for v in range(4):
            t = [inc[p[v]].index(emap[e]) for e in inc[v]]
            rows[p[v]] = (v, tuple(order_id[normalize(tuple(t[i] for i in q))]
                                   for q in orders))
        return rows
    ident = tuple(range(4))
    for p in permutations(ident):
        if p == ident:
            continue
        mapped = [(min(p[u],p[v]), max(p[u],p[v]), k) for u,v,k in edges]
        if all(e in eid for e in mapped):
            yield action(p, [eid[e] for e in mapped])
    for i, (u,v,k) in enumerate(edges):
        if k:
            j = eid[u,v,k-1]
            m = list(range(len(edges)))
            m[i], m[j] = m[j], m[i]
            yield action(ident, m)

def orbits(edges, inc):
    gens = list(actions(edges, inc))
    seen = set()
    for x in product(range(12), repeat=4):
        if x in seen:
            continue
        seen.add(x)
        stack, weight = [x], 0
        while stack:
            y = stack.pop()
            weight += 1
            for g in gens:
                z = tuple(row[y[v]] for v,row in g)
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        yield x, weight
    assert len(seen) == 12**4

def expand(edges, inc, x):
    G = nx.Graph()
    G.add_nodes_from(range(5*len(inc)))
    for v, o in enumerate(x):
        q = orders[o]
        G.add_edges_from((5*v + q[i-1], 5*v + q[i]) for i in range(5))
    for e, (u,v,k) in enumerate(edges):
        G.add_edge(5*u + inc[u].index(e), 5*v + inc[v].index(e))
    assert nx.is_connected(G) and all(d == 3 for _,d in G.degree())
    return G

def negative_certificate(G, D):
    print("NEGATIVE edges =", sorted(tuple(sorted(e)) for e in G.edges()), flush=True)
    def compatible(r):
        H = nx.Graph()
        H.add_nodes_from(G)
        H.add_edges_from((i,j) for i,j in combinations(G,2) if D[i][j] > r)
        return H
    HA, HB = compatible(2), compatible(3)
    nb = npairs = 0
    for B in chain([()], nx.enumerate_all_cliques(HB)):
        nb += 1
        H = HA.subgraph(set(G) - set(B))
        for A in nx.find_cliques(H) if len(H) else [()]:
            R = G.subgraph(set(H) - set(A))
            C = next(c for c in nx.cycle_basis(R) if len(c) % 2)
            assert all(G.has_edge(C[i-1], C[i]) for i in range(len(C)))
            print("B,A,odd_cycle", tuple(sorted(B)), tuple(sorted(A)), tuple(C))
            npairs += 1
    print("certificate_counts", nb, npairs, flush=True)

def var(i,c):
    return 4*i+c+1

def counters(n):
    b = [var(i,3) for i in range(n)]
    hits = [var(i,c) for i in range(n) for c in (2,3)]
    with ITotalizer(lits=b, ubound=n//5, top_id=4*n) as t:
        with ITotalizer(lits=hits, ubound=2*(n//5), top_id=t.top_id) as s:
            return t.cnf.clauses + s.cnf.clauses, list(t.rhs), list(s.rhs)

def test(G, aux):
    n = len(G)
    D = dict(nx.all_pairs_shortest_path_length(G))
    clauses, brhs, hrhs = aux
    clauses = list(clauses)
    radii = (1,1,2,3)
    for i in G:
        row = [var(i,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
    for i,j in combinations(G,2):
        clauses.extend([-var(i,c),-var(j,c)] for c,r in enumerate(radii) if D[i][j] <= r)
    with Solver(name="g4", bootstrap_with=clauses) as sat:
        if not sat.solve():
            negative_certificate(G, D)
            raise SystemExit
        result = []
        for rhs, lo, hi, cols in [(brhs,0,n//5,(3,)), (hrhs,n//5,2*(n//5),(2,3))]:
            for k in range(lo,hi+1):
                if sat.solve(assumptions=[-rhs[k]]):
                    pos = set(v for v in sat.get_model() if v > 0)
                    col = [next(c for c in range(4) if var(i,c) in pos) for i in range(n)]
                    assert sum(c in cols for c in col) == k
                    assert all(col[i] != col[j] or D[i][j] > radii[col[i]]
                               for i,j in combinations(G,2))
                    result.append((k, ''.join(map(str,col))))
                    break
            else:
                raise AssertionError("pentagon upper bound violated")
    return result

aux = counters(20)
for spec in [(4,1,0), (3,2,0), (3,1,1), (2,2,1)]:
    edges, inc = skeleton(*spec)
    labelled, reps = Counter(), Counter()
    sharp = None
    for x, weight in orbits(edges, inc):
        G = expand(edges, inc, x)
        (b, cb), (h, ch) = test(G, aux)
        labelled[b,h] += weight
        reps[b,h] += 1
        if sharp is None or (b,h) > sharp[0]:
            sharp = ((b,h), nx.to_graph6_bytes(G, header=False).decode().strip(), cb, ch)
    assert sum(labelled.values()) == 20736
    print("skeleton", spec, "orbits", sum(reps.values()),
          "histogram (minimum_B, independently_minimum_total_hits): (labelled,orbits)",
          {k:(labelled[k],reps[k]) for k in sorted(reps)},
          "sharp ((minB,minHits), graph6, minB_colouring, minHits_colouring)", sharp,
          flush=True)
```
