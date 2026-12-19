```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

print("Local census inputs:", sorted(
    str(p) for p in Path(".").rglob("*")
    if p.is_file() and (p.suffix.lower() in {".g6", ".s6", ".snark"}
                        or any(s in p.name.lower() for s in ("oddness", "snark44", "snarks44", "snark_44")))
), flush=True)

# Generate candidates offline. Accept one as a census member only after
# checking its order, simplicity, cubicity, cyclic connectivity and oddness.
P = nx.petersen_graph()
ports = [sorted(set(P[v]) - {0, 1}) for v in (0, 1)]
P.remove_nodes_from((0, 1))
idx = {v: i for i, v in enumerate(sorted(P))}
def copy_vertex(i, v):
    return 8*i + idx[v]

core = nx.Graph()
for i in range(5):
    core.add_edges_from((copy_vertex(i, a), copy_vertex(i, b)) for a, b in P.edges())
    j = (i + 1) % 5
    a, b = [copy_vertex(i, v) for v in ports[1]]
    c, d = [copy_vertex(j, v) for v in ports[0]]
    core.add_edges_from([(a, c), (b, 40+i), (d, 40+i)])
assert len(core) == 45 and sum(3-d for _, d in core.degree()) == 5

def completions(g, stubs):
    if not stubs:
        yield g
        return
    a = stubs[0]
    tried = set()
    for i in range(1, len(stubs)):
        b = stubs[i]
        if b == a or b in tried or g.has_edge(a, b):
            continue
        tried.add(b)
        g.add_edge(a, b)
        yield from completions(g, stubs[1:i] + stubs[i+1:])
        g.remove_edge(a, b)

def residual_completions(g, removed):
    h = g.copy()
    h.remove_nodes_from(removed)
    stubs = [v for v, d in h.degree() for _ in range(3-d)]
    yield from completions(h, stubs)

def candidates():
    # One representative per rotation suffices for the deleted vertex.
    for v in list(range(8)) + [40]:
        for g in residual_completions(core, [v]):
            yield ("delete", v), g
    for gap in (1, 2):
        parent = core.copy()
        parent.add_edge(40, 40+gap)
        parent.add_edges_from((45, 40+i) for i in range(5) if i not in (0, gap))
        for a, b in sorted(parent.edges()):
            for g in residual_completions(parent, [a, b]):
                yield ("reduce", gap, a, b), g

def factor_histogram(g):
    # Enumerate perfect matchings exactly; stop early only on a factor
    # proving that the graph does NOT have oddness four.
    n = len(g)
    adj = [sum(1 << u for u in g[v]) for v in range(n)]
    allv = (1 << n) - 1
    mate = [0]*n
    hist = Counter()
    def visit(left):
        if not left:
            unseen = allv
            odd = 0
            while unseen:
                bit = unseen & -unseen
                length = 0
                while bit:
                    unseen ^= bit
                    v = bit.bit_length()-1
                    step = adj[v] & unseen & ~mate[v]
                    bit = step & -step
                    length += 1
                odd += length % 2
            hist[odd] += 1
            return odd < 4
        scan = left
        best = 4
        while scan:
            bit = scan & -scan
            scan ^= bit
            v = bit.bit_length()-1
            possible = adj[v] & left
            count = possible.bit_count()
            if count == 0:
                return False
            if count < best:
                best, start, choices = count, bit, possible
                if best == 1:
                    break
        v = start.bit_length()-1
        while choices:
            bit = choices & -choices
            choices ^= bit
            mate[v], mate[bit.bit_length()-1] = bit, start
            if visit(left ^ start ^ bit):
                return True
        return False
    if visit(allv):
        return None
    return tuple(sorted(hist.items()))

def cyclically_four(g):
    # After two deletions, a bridge is harmless exactly when it isolates
    # one vertex. In the original cubic graph every other 3-cut is cyclic
    # on both sides (once cuts of size <3 have been excluded).
    h = g.copy()
    for e, f in combinations(list(g.edges()), 2):
        h.remove_edges_from((e, f))
        if not nx.is_connected(h):
            return False
        if any(h.degree(a) > 1 and h.degree(b) > 1 for a, b in nx.bridges(h)):
            return False
        h.add_edges_from((e, f))
    return True

def packing(g):
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    ix = {e:i for i, e in enumerate(edges)}
    line = nx.Graph()
    line.add_nodes_from(range(len(edges)))
    for v in g:
        ids = [ix[tuple(sorted((v, u)))] for u in g[v]]
        line.add_edges_from(combinations(ids, 2))
    dist = dict(nx.all_pairs_shortest_path_length(line))
    def x(i, k):
        return 4*i+k+1
    cnf = []
    for i in line:
        cnf.extend([[-x(i,k), -x(i,l)] for k, l in combinations(range(4), 2)])
        for j in range(i):
            if dist[i][j] <= 2:
                cnf.extend([[-x(i,k), -x(j,k)] for k in range(4)])
    for v in g:
        cnf.append([x(ix[tuple(sorted((v,u)))], k) for u in g[v] for k in range(4)])
    cuts = []
    with Glucose4(bootstrap_with=cnf) as solver:
        while solver.solve():
            positive = set(z for z in solver.get_model() if z > 0)
            word = [next((2+k for k in range(4) if x(i,k) in positive), -1) for i in line]
            r = nx.Graph()
            r.add_nodes_from(g)
            r.add_edges_from(edges[i] for i in line if word[i] < 0)
            assert max(dict(r.degree()).values()) <= 2
            odd = [c for c in nx.cycle_basis(r) if len(c) % 2]
            if odd:
                for c in odd:
                    ids = [ix[tuple(sorted((v,c[j-1])))] for j,v in enumerate(c)]
                    cuts.append(ids)
                    clause = [x(i,k) for i in ids for k in range(4)]
                    cnf.append(clause)
                    solver.add_clause(clause)
                continue
            for (a,b), k in nx.bipartite.color(nx.line_graph(r)).items():
                word[ix[tuple(sorted((a,b)))]] = k
            minima = tuple(min((dist[i][j] for i,j in combinations(line,2)
                                if word[i] == word[j] == k), default=999) for k in range(6))
            assert all(k in range(6) for k in word)
            assert all(d >= (2 if k < 2 else 3) for k,d in enumerate(minima))
            return {"word": "".join(map(str,word)), "sizes": tuple(word.count(k) for k in range(6)),
                    "minimum_distances": minima, "odd_cycle_cuts": len(cuts)}
    with Glucose4(bootstrap_with=cnf, with_proof=True) as fresh:
        assert not fresh.solve()
        proof = fresh.get_proof()
    return {"UNSAT": True, "odd_cycles_edge_indices": cuts, "DRUP_lines": len(proof)}

stats = Counter()
seen = set()
representatives = []
for origin, raw in candidates():
    stats["generated"] += 1
    g = nx.convert_node_labels_to_integers(raw, ordering="sorted")
    assert len(g) == 44 and g.number_of_edges() == 66 and all(d == 3 for _,d in g.degree())
    code = nx.to_graph6_bytes(g, nodes=range(44), header=False).strip().decode()
    if code in seen:
        continue
    seen.add(code)
    if not nx.is_connected(g) or any(nx.triangles(g).values()):
        continue
    stats["oddness_tested"] += 1
    hist = factor_histogram(g)
    if not hist or hist[0][0] != 4:
        continue
    stats["oddness_four_labeled"] += 1
    if any(hist == h and nx.is_isomorphic(g, old) for h, old, _ in representatives):
        continue
    member = cyclically_four(g)
    representatives.append((hist, g, member))
    if member:
        stats["nonisomorphic_census_members"] += 1
        # Serialize in exactly vertex order 0,...,43, the order used by word.
        ordered = nx.Graph()
        ordered.add_nodes_from(range(44))
        ordered.add_edges_from(g.edges())
        graph6 = nx.to_graph6_bytes(ordered, header=False).strip().decode()
        assert set(tuple(sorted(e)) for e in nx.from_graph6_bytes(graph6.encode()).edges()) == \
               set(tuple(sorted(e)) for e in g.edges())
        print("MEMBER", origin, "graph6", repr(graph6), "factor_histogram", hist,
              "certificate", packing(g), flush=True)
print("SUMMARY", dict(stats), "distinct_labeled_inputs", len(seen), flush=True)
```
