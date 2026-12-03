```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

C = nx.cycle_graph(8)
C.add_edges_from([(0, 4), (1, 5)])
seeds = [C] + [nx.from_graph6_bytes(s.encode()) for s in (
    "OBOGcSC_HG?R_??Gg?@?@", "OIOGcSC_HG?R_??Gc??_@",
    "O]?GOKG?[@GBG?C?__?C@", "OAOg_S?_cA?dK??KoCB??",
    "OIO__SC_cAOCK??K`_??X")]
aut = [list(nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter()) for g in seeds]

def glue(A, B, pairs):
    U = A.copy()
    right = {b: a for a, b in pairs}
    for b in sorted(B):
        if b not in right:
            right[b] = len(U)
            U.add_node(right[b])
    U.add_edges_from((right[v], right[w]) for v, w in B.edges())
    return U, right

def orbit(i, j, pairs):
    O = {tuple(sorted((p[a], q[b]) for a, b in pairs))
         for p in aut[i] for q in aut[j]}
    if i == j:
        O |= {tuple(sorted((b, a) for a, b in z)) for z in O}
    return O

def enumerate_pair(i, j):
    A, B = seeds[i], seeds[j]
    n, m = len(A), len(B)
    def x(a, b): return 1 + a*m + b
    def left(a): return 1 + n*m + a
    def right(b): return 1 + n*m + n + b
    with Solver(name="g3") as sat:
        add = sat.add_clause
        for Z, present in [
            *[([x(a,b) for b in B], left(a)) for a in A],
            *[([x(a,b) for a in A], right(b)) for b in B]]:
            add([-present, *Z])
            for z in Z:
                add([-z, present])
            for z, w in combinations(Z, 2):
                add([-z, -w])
        add([-left(a) for a in A])
        add([-right(b) for b in B])
        # Every clique of A lies in an edge: A is triangle-free without isolates.
        for u, v in A.edges():
            add([left(a) for a in A if a not in (u,v)])
        for a, u in combinations(A, 2):
            for b, v in combinations(B, 2):
                if A.has_edge(a,u) != B.has_edge(b,v):
                    add([-x(a,b), -x(u,v)])
                    add([-x(a,v), -x(u,b)])
        # At a matched pair, deg_union = deg_A + deg_B - deg_shared.
        # Require at least deg_A+deg_B-3 selected neighbors on either side.
        for a in A:
            for b in B:
                for T in combinations(A[a], 4 - B.degree(b)):
                    add([-x(a,b), *map(left, T)])
                for T in combinations(B[b], 4 - A.degree(a)):
                    add([-x(a,b), *map(right, T)])
        while sat.solve():
            pos = set(y for y in sat.get_model() if y > 0)
            pairs = tuple((a,b) for a in A for b in B if x(a,b) in pos)
            O = orbit(i, j, pairs)
            for z in O:
                dom = {a for a, b in z}
                add([-x(a,b) for a,b in z] + [left(a) for a in A if a not in dom])
            yield pairs, len(O)

expected = ((0,2),(1,3),(2,0),(3,1),(10,12),(11,13),(12,10),(13,11))
counts = Counter()
by_size = Counter()
for i, A in enumerate(seeds):
    for j in range(i, len(seeds)):
        for f, multiplicity in enumerate_pair(i, j):
            U, _ = glue(A, seeds[j], f)
            assert max(dict(U.degree()).values()) <= 3 and not any(nx.triangles(U).values())
            H = A.subgraph([a for a,b in f])
            planar, witness = nx.check_planarity(U, counterexample=True)
            counts["subcubic orbits"] += 1
            counts["labeled maps (fixed seed order)"] += multiplicity
            counts["disconnected subcubic orbits"] += not nx.is_connected(H)
            by_size[len(f), planar] += 1
            if planar:
                witness.check_structure()
                assert i == j == 3 and expected in orbit(i, j, f)
                counts["planar orbits"] += 1
                counts["planar labeled maps"] += multiplicity
            else:
                # The extracted subgraph must be a subdivision of K_3,3.
                K = nx.Graph(witness)
                assert all(U.has_edge(u,v) for u,v in K.edges())
                while any(d == 2 for _, d in K.degree()):
                    v = next(v for v, d in K.degree() if d == 2)
                    u, w = K[v]
                    assert u != w and not K.has_edge(u,w)
                    K.remove_node(v)
                    K.add_edge(u,w)
                assert nx.is_isomorphic(K, nx.complete_bipartite_graph(3,3))
                counts["verified K3,3 subdivisions"] += 1
print("independent SAT enumeration:", dict(counts))
print("(shared order, planar) orbit counts:", sorted(by_size.items()))
assert counts["subcubic orbits"] == 16 and counts["planar orbits"] == 1

U, right = glue(seeds[3], seeds[3], expected)
S = {a for a,b in expected}
H = U.subgraph(S)
print("shared edges:", sorted(H.edges()), "is chorded C8:", nx.is_isomorphic(H,C))
print("union edges:", sorted(U.edges()), "right vertex labels:", sorted(right.items()))
ind = [0]
for v in sorted(U):
    nb = sum(1 << u for u in U[v])
    ind += [z | (1 << v) for z in ind if not (z & nb)]
hist = Counter(z.bit_count() for z in ind)
print("independence polynomial coefficients:", [hist[k] for k in range(max(hist)+1)])
print("n, alpha, number of independent sets:", len(U), max(hist), len(ind))

def ticket(v, k): return 1 + 8*v + k
with Solver(name="g3") as sat:
    for v in U:
        row = [ticket(v,k) for k in range(8)]
        for T in combinations(row, 6):
            sat.add_clause(T)
        for T in combinations(row, 4):
            sat.add_clause([-z for z in T])
    for u,v in U.edges():
        for k in range(8):
            sat.add_clause([-ticket(u,k), -ticket(v,k)])
    u, v = next(iter(U.edges()))
    for k in range(3):
        sat.add_clause([ticket(u,k)])
        sat.add_clause([ticket(v,3+k)])
    ok = sat.solve()
    print("eight equally likely tickets feasible:", ok)
    if ok:
        pos = set(sat.get_model())
        tickets = sorted(sum(1 << v for v in U if ticket(v,k) in pos) for k in range(8))
        independent = set(ind)
        assert all(t in independent for t in tickets)
        cover = [sum(t >> v & 1 for t in tickets) for v in sorted(U)]
        assert set(cover) == {3}
        print("union tickets, hex (bit v for vertex v):", " ".join(f"{t:06x}" for t in tickets))
        print("coverage:", cover)
        print("common trace multiset (left labels):",
              sorted((hex(t),m) for t,m in Counter(
                  z & sum(1 << v for v in S) for z in tickets).items()))
```
