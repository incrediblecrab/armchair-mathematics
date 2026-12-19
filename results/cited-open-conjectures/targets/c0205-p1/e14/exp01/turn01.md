```python
from itertools import combinations, product
import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Solver

A = tuple(range(5))
B = tuple(range(5, 12))
V = A + B
H = tuple(product(B, A))
deletions = [s for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 79

def test(name, F):
    F = frozenset(F)
    pool = IDPool()
    new = pool.id
    with Solver(name="g3") as sat:
        add = sat.add_clause
        arc = {(u, v): new() for u in V for v in V if u != v
               and (u not in A or v not in B or (u, v) in F)}
        for e in F:
            add([arc[e]])

        # Exact unary addition: result[i] means the sum is at least i+1.
        def merge(L, R):
            T = [new() for _ in range(len(L) + len(R))]
            for i in range(len(L) + 1):
                for j in range(len(R) + 1):
                    if i + j:
                        add(([-L[i-1]] if i else []) + ([-R[j-1]] if j else [])
                            + [T[i+j-1]])
                    if i + j < len(T):
                        add(([L[i]] if i < len(L) else [])
                            + ([R[j]] if j < len(R) else []) + [-T[i+j]])
            for lo, hi in zip(T, T[1:]):
                add([-hi, lo])
            return T

        def total(groups):
            while len(groups) > 1:
                groups = [merge(groups[i], groups[i+1]) if i+1 < len(groups)
                          else groups[i] for i in range(0, len(groups), 2)]
            return groups[0]

        def exact(bits, k):
            t = total([[x] for x in bits])
            if k:
                add([t[k-1]])
            if k < len(t):
                add([-t[k]])
            return t

        internal_counts = []
        aa = bb = 0
        for u in A:
            k = 3 - sum(p == u for p, q in F)
            aa += k
            internal_counts.append(exact([arc[u, v] for v in A if u != v], k))
        for v in B:
            k = 3 - sum(q == v for p, q in F)
            bb += k
            internal_counts.append(exact([arc[u, v] for u in B if u != v], k))
        for v in A:
            add([arc[u, v] for u in B])
            add([total([[arc[u, v]] for u in V if u != v])[3]])
        for u in B:
            add([arc[u, v] for v in A])
            add([total([[arc[u, v]] for v in V if u != v])[3]])
        h = len(V) - 1
        exact([arc[e] for e in H], h)

        FG = nx.Graph()
        FG.add_edges_from(F)
        comps = [frozenset(e for e in F if e[0] in c)
                 for c in nx.connected_components(FG)]
        mixed = []
        for mask in range(1 << len(comps)):
            L = frozenset(e for i, c in enumerate(comps) if mask >> i & 1 for e in c)
            R = F - L
            if (1 <= len(L) <= 3 and len({v for u, v in L}) == len(L)
                    and len({u for u, v in R}) == len(R)):
                mixed.append((L, R))

        X, Y, S = {}, {}, {}
        for e in H:
            u, v = e
            on = arc[e]
            x, y, s = ([new() for _ in V] for _ in range(3))
            X[e], Y[e], S[e] = x, y, s
            for i in V:
                colors = [x[i], y[i], s[i]]
                add([-on] + colors)
                for c in colors:
                    add([-c, on])
                for c, d in combinations(colors, 2):
                    add([-c, -d])
            st = total([[z] for z in s])
            add([-on, st[1]])
            add([-st[2]])
            add([-on, x[u]])
            add([-on, y[v]])
            for f, z in arc.items():
                if f != e:
                    add([-x[f[0]], -y[f[1]], -z])

            px, py = new(), new()
            modes = [px, py]
            for i in A:
                add([-px, -x[i]])
            for j in B:
                add([-py, -y[j]])
            for L, R in mixed:
                m = new()
                modes.append(m)
                for i, j in L:
                    add([-m, x[i]])
                    add([-m, -y[j]])
                for i, j in R:
                    add([-m, -x[i]])
                    add([-m, y[j]])
            add([-on] + modes)

        # Lemma 2.1: disjoint X's at each common head, disjoint Y's at
        # each common tail. All cuts use the same underlying arc variables.
        for w in V:
            for v in A:
                for u, t in combinations(B, 2):
                    add([-X[u, v][w], -X[t, v][w]])
            for u in B:
                for v, t in combinations(A, 2):
                    add([-Y[u, v][w], -Y[u, t][w]])

        # Sum these disjointness constraints. At head v an X-slot cannot
        # use v or any internal predecessor of v (it would also cross).
        # At tail u a Y-slot cannot use u or any internal successor of u.
        # Each internal arc therefore consumes one distinct slot; each
        # selected heavy arc needs |X|+|Y| = 10 other slots.
        slots = (len(A) + len(B)) * (len(V) - 1)
        demand = h * (len(V) - 2)
        internal = total(internal_counts)
        add([-internal[slots - demand]])  # internal arc count <= slots - demand

        models = 0
        while sat.solve():
            models += 1
            pos = {z for z in sat.get_model() if z > 0}
            E = {e for e, z in arc.items() if z in pos}
            tree = nx.Graph()
            tree.add_nodes_from(V)
            tree.add_edges_from(E.intersection(H))
            C = nx.node_connected_component(tree, 0)
            if len(C) != len(V):
                add([arc[u, v] for u, v in H if (u in C) != (v in C)])
                continue

            D = nx.DiGraph()
            D.add_nodes_from(V)
            D.add_edges_from(E)
            passed = 0
            for s in deletions:
                G = D.subgraph(set(V) - set(s))
                if nx.is_strongly_connected(G):
                    passed += 1
                    continue
                P = next(c for c in nx.strongly_connected_components(G)
                         if all(j in c for i in c for j in G[i]))
                Q = set(G) - P
                add([z for (i, j), z in arc.items() if i in P and j in Q])
            if passed != 79:
                continue
            cert = {}
            for e in sorted(E.intersection(H)):
                p, s, q = (tuple(i for i in V if table[e][i] in pos)
                           for table in (X, S, Y))
                assert len(s) == 2 and E.intersection(product(p, q)) == {e}
                cert[e] = (p, s, q)
            assert len(cert) == 11 and len(E) - len(cert) == 32
            assert all(D.out_degree(u) == 3 or D.in_degree(v) == 3
                       for u, v in E - set(cert))
            print(name, "SAT", {u: sorted(D[u]) for u in V},
                  "deletions passed", passed, "heavy witnesses", cert, flush=True)
            return
        print(name, "UNSAT", "mixed assignments", len(mixed),
              "internal A,B", (aa, bb), "X,Y capacities",
              (len(A)*(len(V)-1)-aa, len(B)*(len(V)-1)-bb),
              "total capacity", slots-aa-bb, "demand", demand,
              "models before connectivity refinement", models, flush=True)

test("4K2", [(0,5), (1,6), (2,7), (3,8)])
test("P4+K2", [(0,5), (1,5), (1,6), (2,7)])
test("P3(A)+2K2", [(0,5), (0,6), (1,7), (2,8)])
test("P3(B)+2K2", [(0,5), (1,5), (2,6), (3,7)])
```
