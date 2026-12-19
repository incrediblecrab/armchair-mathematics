```python
from itertools import combinations, permutations, product
from collections import defaultdict
import networkx as nx
from pysat.solvers import Minisat22

names = ["".join(t) for t in combinations("12345", 2)]
idx = names.index
P = nx.Graph()
P.add_nodes_from(range(10))
P.add_edges_from((i, j) for i, j in combinations(range(10), 2)
                 if set(names[i]).isdisjoint(names[j]))
deleted = (idx("12"), idx("34"))
keep = [v for v in P if v not in deleted]
F = nx.relabel_nodes(P.subgraph(keep), {v: i for i, v in enumerate(keep)}, copy=True)
fp = tuple(keep.index(idx(s)) for s in ("15", "25", "35", "45"))
assert set(fp) == {v for v in F if F.degree(v) == 2}
perms = list(permutations(range(4)))
tuples = list(product(range(4), repeat=4))
s = (1, 1, 2, 3)

def cut(H, p):
    K = H.copy()
    K.remove_edges_from((p[:2], p[2:]))
    assert len(set(p)) == 4 and K.number_of_edges() == H.number_of_edges() - 2
    return K

def join(K, p, perm):
    n = len(K)
    G = K.copy()
    G.add_nodes_from(range(n, n + 8))
    G.add_edges_from((n + a, n + b) for a, b in F.edges)
    G.add_edges_from((v, n + fp[j]) for v, j in zip(p, perm))
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G

def var(v, c):
    return 4*v + c + 1

def cnf(G):
    clauses = []
    for v in G:
        row = [var(v, c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-a, -b] for a, b in combinations(row, 2))
        for w, d in nx.single_source_shortest_path_length(G, v, cutoff=3).items():
            if v < w:
                clauses.extend([-var(v, c), -var(w, c)] for c in range(4) if d <= s[c])
    return clauses

def checked_model(G, solver):
    positive = {x for x in solver.get_model() if x > 0}
    col = []
    for v in range(len(G)):
        c, = [c for c in range(4) if var(v, c) in positive]
        col.append(c)
    assert all(col[v] != col[w] for v, w in G.edges)
    # Disjoint closed neighbourhoods exclude distances <= 2. An edge
    # between two such neighbourhoods also excludes their owners from colour 3.
    for c in (2, 3):
        owner = {}
        for v in G:
            if col[v] == c:
                for w in (v, *G[v]):
                    assert w not in owner
                    owner[w] = v
        if c == 3:
            assert all(owner[a] == owner[b] for a, b in G.edges
                       if a in owner and b in owner)
    return "".join(map(str, col))

def profiles(G, p):
    mask, witness = 0, None
    with Minisat22(bootstrap_with=cnf(G)) as solver:
        for i, t in enumerate(tuples):
            if solver.solve(assumptions=[var(v, c) for v, c in zip(p, t)]):
                w = checked_model(G, solver)
                assert tuple(int(w[v]) for v in p) == t
                mask |= 1 << i
                if witness is None:
                    witness = w
    return mask, witness

def negative(G, recipe):
    print("UNSAT candidate; retain for proof:", recipe,
          "edges", sorted(tuple(sorted(e)) for e in G.edges), flush=True)
    raise SystemExit

def edgepair_orbits(G):
    edges = sorted(tuple(sorted(e)) for e in G.edges)
    pairs = {(e, f) for e, f in combinations(edges, 2) if set(e).isdisjoint(f)}
    maps = list(nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    unseen, out = pairs.copy(), []
    while unseen:
        e, f = min(unseen)
        orbit = {tuple(sorted(tuple(sorted((m[a], m[b]))) for a, b in (e, f)))
                 for m in maps}
        assert orbit <= unseen
        unseen -= orbit
        out.append((e + f, len(orbit)))
    assert sum(k for _, k in out) == len(pairs)
    return out, len(maps)

with Minisat22(bootstrap_with=cnf(P)) as solver:
    assert not solver.solve()
po, _ = edgepair_orbits(P)
assert len(po) == 2
print("Petersen control UNSAT; disjoint edge-pair orbit sizes", sorted(k for _, k in po))

hosts = []
for r, labels in enumerate([("12", "34", "15", "23"), ("12", "34", "13", "24")]):
    p = tuple(map(idx, labels))
    K = cut(P, p)
    pre, _ = profiles(K, p)
    groups = defaultdict(list)
    for j, perm in enumerate(perms):
        G = join(K, p, perm)
        post, witness = profiles(G, p)
        if not post:
            negative(G, (labels, perm))
        assert not post & ~pre
        h = next((i for i, (H, *_) in enumerate(hosts) if nx.is_isomorphic(G, H)),
                 len(hosts))
        if h == len(hosts):
            hosts.append((G, r, perm, witness))
        groups[(post, h)].append(j)
    print("first cut", labels, "pre count/mask", pre.bit_count(), hex(pre), flush=True)
    for (post, h), js in groups.items():
        print("  post count/mask, host, lex permutation indices:",
              post.bit_count(), hex(post), h, js)
print("distinct order-18 hosts", len(hosts), flush=True)
for h, (_, r, perm, witness) in enumerate(hosts):
    print("host", h, "first cut index", r, "permutation", perm, "colouring", witness)

total = weighted = 0
for h, (H, r, first_perm, _) in enumerate(hosts):
    orbits, aut = edgepair_orbits(H)
    assert sum(k for _, k in orbits) == 297
    nchecked = covered = 0
    sample = None
    for p, k in orbits:
        K = cut(H, p)
        for perm in perms:
            G = join(K, p, perm)
            with Minisat22(bootstrap_with=cnf(G)) as solver:
                if not solver.solve():
                    negative(G, (r, first_perm, p, perm))
                w = checked_model(G, solver)
            if sample is None:
                sample = (p, perm, w)
            nchecked += 1
            covered += k
    total += nchecked
    weighted += covered
    print("order 26 from host", h, "|Aut|", aut, "edge-pair orbits", len(orbits),
          "checked SAT", nchecked, "labelled joins covered", covered,
          "sample (ports, permutation, colouring)", sample, flush=True)
print("DONE: order-26 SAT witnesses checked", total, "labelled joins covered", weighted)
```
