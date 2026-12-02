```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="packing-ring-"))
lib = r'''
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def edge(u, v):
    return tuple(sorted((u, v)))

def edges(G):
    return sorted(edge(u, v) for u, v in G.edges())

def bases():
    P = nx.petersen_graph()
    a, b = 0, 1
    left = sorted(set(P[a]) - {b})
    right = sorted(set(P[b]) - {a})
    E = edges(P)
    yield "P", P, None
    B = []
    for near in (True, False):
        e, f = next((e, f) for e, f in combinations(E, 2)
                    if not set(e) & set(f)
                    and any(P.has_edge(u, v) for u in e for v in f) == near)
        G = P.copy()
        G.remove_edges_from([e, f])
        G.add_edges_from((10+u, 10+v) for u, v in E
                         if not {u, v} & {a, b})
        G.add_edges_from(zip(e+f, [10+x for x in left+right]))
        assert len(G) == 18 and all(d == 3 for _, d in G.degree())
        assert nx.is_connected(G)
        B.append(G)
        yield ("Bnear" if near else "Bfar"), G, (e, f, left, right)
    assert not nx.is_isomorphic(*B)

def cuts(G, kind):
    E = edges(G)
    if kind == "vertices":
        return [(e,) for e in E]
    return [(e, f) for e, f in combinations(E, 2) if not set(e) & set(f)]

def cut_image(cut, aut):
    return tuple(sorted(edge(aut[u], aut[v]) for u, v in cut))

def pieces(G, kind):
    autos = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    unseen = set(cuts(G, kind))
    while unseen:
        cut = min(unseen)
        images = [cut_image(cut, p) for p in autos]
        orbit = set(images)
        unseen.difference_update(orbit)
        H = G.copy()
        if kind == "vertices":
            u, v = cut[0]
            roots = sorted((set(G[u]) | set(G[v])) - {u, v})
            H.remove_nodes_from([u, v])
        else:
            roots = sorted(x for e in cut for x in e)
            H.remove_edges_from(cut)
        assert len(set(roots)) == 4 and all(H.degree(x) == 2 for x in roots)
        leaves = [100+i for i in range(4)]
        H.add_edges_from(zip(roots, leaves))
        stabs = [p for p, im in zip(autos, images) if im == cut]
        yield cut, len(orbit), H, roots, leaves, stabs

def fragment_cnf(H):
    E = edges(H)
    idx = {e:i for i, e in enumerate(E)}
    def lit(e, c):
        return 6*idx[e]+1+c
    cl = []
    for e in E:
        row = [lit(e, c) for c in range(6)]
        cl.append(row)
        cl.extend([-a, -b] for a, b in combinations(row, 2))
    for e, f in combinations(E, 2):
        adjacent = bool(set(e) & set(f))
        if adjacent or any(H.has_edge(u, v) for u in e for v in f):
            for c in range(0 if adjacent else 2, 6):
                cl.append([-lit(e, c), -lit(f, c)])
    return E, lit, cl

def independent_check(H, colors):
    L = nx.line_graph(H)
    for e in L:
        for f, d in nx.single_source_shortest_path_length(L, e, cutoff=2).items():
            c = colors[edge(*e)]
            assert d == 0 or colors[edge(*f)] != c or d > (1 if c < 2 else 2)
'''
(work / "ringlib.py").write_text(lib)
exec(lib)
print("WORK", work, flush=True)

# Look for a common certificate contained in every full port relation.
# All stubs take ordinary 0. Input roots may see induced colors 2,3;
# output roots may see 4,5. Any two such fragments compose, including
# at the closing seam. A failed template is NOT an uncolorable graph.
for name, G, recipe in bases():
    print("BASE", name, "Petersen dot-product data", recipe, flush=True)
    for kind in ("vertices", "edges"):
        stats = Counter()
        misses = []
        for cut, multiplicity, H, roots, leaves, stabs in pieces(G, kind):
            stats["cut_orbits"] += 1
            stats["labelled_cuts"] += multiplicity
            E, lit, clauses = fragment_cnf(H)
            stubs = [edge(r, l) for r, l in zip(roots, leaves)]
            fixed = [lit(s, 0) for s in stubs]
            # Each unordered bipartition represents eight ordered splits:
            # swap the two sides (and their palettes), or reverse either side.
            with Solver(name="g4", bootstrap_with=clauses) as S:
                for j in (1, 2, 3):
                    inside = {0, j}
                    assumptions = fixed.copy()
                    for i, r in enumerate(roots):
                        forbidden = (4, 5) if i in inside else (2, 3)
                        for v in H[r]:
                            if v != leaves[i]:
                                assumptions.extend(-lit(edge(r, v), c) for c in forbidden)
                    ok = S.solve(assumptions=assumptions)
                    key = "pass" if ok else "miss"
                    stats["template_"+key] += 1
                    stats["labelled_orderings_"+key] += 8*multiplicity
                    if ok:
                        pos = set(S.get_model())
                        colors = {e: next(c for c in range(6) if lit(e, c) in pos)
                                  for e in E}
                        independent_check(H, colors)
                        for i, r in enumerate(roots):
                            assert colors[stubs[i]] == 0
                            allowed = {0, 1, 2, 3} if i in inside else {0, 1, 4, 5}
                            assert all(colors[edge(r,v)] in allowed for v in H[r])
                    elif len(misses) < 5:
                        misses.append((cut, tuple(roots[i] for i in sorted(inside))))
        assert stats["labelled_orderings_pass"] + stats["labelled_orderings_miss"] == 24*len(cuts(G,kind))
        print(name, kind, dict(stats), "first template misses", misses, flush=True)
```
