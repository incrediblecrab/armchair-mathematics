```python
from pathlib import Path
from itertools import combinations, product, islice
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Look for a supplied catalogue only in the working directory and its data folders.
for folder in (Path("."), Path("data"), Path("graphs"), Path("catalogue")):
    if folder.is_dir():
        print("catalogue candidates:", sorted(p.as_posix() for p in folder.iterdir()
              if p.is_file() and (p.suffix.lower() in {".g6", ".s6", ".mc", ".multicode"}
              or any(s in p.name.lower() for s in ("snark", "oddness", "44vert")))))

def edge(u, v):
    return (min(u, v), max(u, v))

# Reconstruct candidates without assuming that a 44-vertex snark has oddness four.
# I: delete two adjacent Petersen vertices; H: cut two independent Petersen edges.
def ring(h1, h2):
    Q = nx.petersen_graph()
    G = nx.Graph()
    ports = []
    offset = 0
    for kind in (h1, "I", h2, "I", "I"):
        B = Q.copy()
        if kind == "I":
            left = sorted(set(Q[0]) - {1})
            right = sorted(set(Q[1]) - {0})
            B.remove_nodes_from([0, 1])
        else:
            left = (0, 1)
            L = nx.line_graph(Q)
            start = next(e for e in L if edge(*e) == left)
            right = min(edge(*e) for e, d in nx.single_source_shortest_path_length(L, start).items()
                        if d == kind)
            B.remove_edges_from([left, right])
        ren = {v: offset+i for i, v in enumerate(sorted(B))}
        offset += len(B)
        G.add_nodes_from(ren.values())
        G.add_edges_from((ren[u], ren[v]) for u, v in B.edges())
        ports.append(([ren[u] for u in left], [ren[v] for v in right]))
    for i, (_, out) in enumerate(ports):
        G.add_edges_from(zip(out, ports[(i+1) % len(ports)][0]))
    assert len(G) == 44 and nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G

def factors(G):
    adj = [sum(1 << v for v in G[u]) for u in range(len(G))]
    def rec(mask):
        if not mask:
            yield ()
            return
        a = mask & -mask
        u = a.bit_length()-1
        opts = mask & adj[u]
        while opts:
            b = opts & -opts
            opts ^= b
            v = b.bit_length()-1
            for tail in rec(mask ^ a ^ b):
                yield ((u, v),) + tail
    yield from rec((1 << len(G))-1)

def cycles(G, P):
    mate = {u: v for e in P for u, v in (e, e[::-1])}
    unseen = set(G)
    ans = []
    while unseen:
        u = min(unseen)
        prev = mate[u]
        C = []
        while u in unseen:
            unseen.remove(u)
            C.append(u)
            prev, u = u, min(v for v in G[u] if v != prev and v != mate[u])
        assert u == C[0]
        ans.append([edge(v, C[(i+1) % len(C)]) for i, v in enumerate(C)])
    return ans

def cyclic4(G):
    # In a connected cubic graph, a tree shore on t vertices has cut size t+2.
    # Thus a cut of size <=3 is cyclic exactly when neither shore is a singleton.
    E = sorted(edge(*e) for e in G.edges())
    for i, e in enumerate(E):
        H = G.copy()
        H.remove_edge(*e)
        if not nx.is_connected(H) or next(nx.bridges(H), None) is not None:
            return False
        for f in E[i+1:]:
            H.remove_edge(*f)
            if any(not (set(e) & set(f) & set(b)) for b in nx.bridges(H)):
                return False
            H.add_edge(*f)
    return True

def sat_colors(G, R, ordinary):
    R = sorted(R)
    k = ordinary + 4
    def var(i, c):
        return 1 + k*i + c
    with Solver(name="g3") as s:
        for i, e in enumerate(R):
            row = [var(i,c) for c in range(k)]
            s.add_clause(row)
            for x, y in combinations(row, 2):
                s.add_clause([-x,-y])
            for j, f in enumerate(R[:i]):
                incident = bool(set(e) & set(f))
                close = incident or any(G.has_edge(u,v) for u in e for v in f)
                if close:
                    for c in range(0 if incident else ordinary, k):
                        s.add_clause([-var(i,c), -var(j,c)])
        if not s.solve():
            return None
        M = set(s.get_model())
        return {e: next(c for c in range(k) if var(i,c) in M) for i,e in enumerate(R)}

def experiment(G):
    hist = Counter()
    best = None
    for P in factors(G):
        C = cycles(G, P)
        n = sum(len(c) % 2 for c in C)
        hist[n] += 1
        if best is None or n < best[0]:
            best = (n, P, C)
    n, P, C = best
    E = sorted(edge(*e) for e in G.edges())
    print("perfect matchings by odd-cycle count:", sorted(hist.items()),
          "cyclically >=4-edge-connected:", cyclic4(G), flush=True)
    if n != 4:
        return
    odd = [c for c in C if len(c) % 2]
    for trial, B in enumerate(islice(product(*odd), 64), 1):
        col = sat_colors(G, set(P) | set(B), 0)
        if col is None:
            continue
        col = {e: c+2 for e,c in col.items()}
        for c in C:
            if len(c) % 2:
                i = next(i for i,e in enumerate(c) if e in B)
                c = c[i+1:] + c[:i]
            for i,e in enumerate(c):
                col[e] = i % 2
        print("restricted SAT, trial", trial, "cycle lengths", list(map(len,C)),
              "breaks", B)
        break
    else:
        col = sat_colors(G, E, 2)
        print("unrestricted solver:", "SAT" if col is not None else "UNSAT, needs proof")
        if col is None:
            print("uncertified candidate edges:", E)
            return
    assert set(col) == set(E)
    for k in range(6):
        F = {e for e in E if col[e] == k}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if k >= 2:
            assert {edge(*e) for e in G.subgraph(U).edges()} == F
    print("verified colors in lexicographic edge order:", "".join(str(col[e]) for e in E), flush=True)

for a,b in ((2,2), (2,3), (3,3)):
    print("ring H(%d),I,H(%d),I,I" % (a,b), flush=True)
    experiment(ring(a,b))
```
