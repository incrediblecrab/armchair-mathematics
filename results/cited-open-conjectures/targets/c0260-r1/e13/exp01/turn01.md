```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

def edge(u, v):
    return min(u, v), max(u, v)

P = nx.petersen_graph()

def blanusa(second):
    G = P.copy()
    G.remove_edges_from([(0, 1), second])
    Q = P.copy()
    Q.remove_nodes_from([0, 1])
    G.update(nx.relabel_nodes(Q, lambda x: x + 10))
    G.add_edges_from(zip((0, 1, *second), (14, 15, 12, 16)))
    return G

partners = [("P", P), ("B-near", blanusa((2, 3))),
            ("B-far", blanusa((3, 8)))]
assert not nx.is_isomorphic(partners[1][1], partners[2][1])

# A single old host edge has profile (old color, left mask, right mask).
# A mask records exactly the induced colors among the two surviving edges.
def profiles():
    out = []
    for c in range(6):
        masks = []
        for D in combinations([x for x in range(6) if x != c], 2):
            masks.append(sum(1 << x for x in D if x >= 2))
        out.extend((c, a, b) for a, b in product(set(masks), repeat=2)
                   if not a & b)
    return sorted(out)

single = profiles()
def dominates(q, p):
    return (q[0] == p[0] and q[1] & p[1] == p[1]
            and q[2] & p[2] == p[2])

maximal = [p for p in single
           if not any(q != p and dominates(q, p) for q in single)]
group = [a + b for a in permutations(range(2))
         for b in permutations(range(2, 6))]
actions = []
for g in group:
    def transform_mask(m):
        return sum(1 << g[i] for i in range(2, 6) if m & (1 << i))
    actions.append({p: (g[p[0]], transform_mask(p[1]), transform_mask(p[2]))
                    for p in single})

def pair_orbits(profs):
    todo = set(product(profs, repeat=2))
    ans = []
    for p, q in sorted(todo):
        if (p, q) in todo:
            orb = {(t[p], t[q]) for t in actions}
            todo.difference_update(orb)
            ans.append((p, q, len(orb)))
    assert not todo and sum(n for _, _, n in ans) == len(profs)**2
    return ans

fullreps, maxreps = pair_orbits(single), pair_orbits(maximal)
print("single profiles, maximal single, ordered pair orbits, maximal pair orbits:",
      len(single), len(maximal), len(fullreps), len(maxreps), flush=True)

def deletion_orbits(G):
    aut = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    rest = {edge(*e) for e in G.edges}
    reps = []
    while rest:
        u, v = min(rest)
        orb = {edge(f[u], f[v]) for f in aut}
        reps.append(((u, v), len(orb)))
        rest -= orb
    return len(aut), reps

def fragment(G, uv):
    u, v = uv
    roots = sorted(set(G[u]) - {v}) + sorted(set(G[v]) - {u})
    assert len(set(roots)) == 4
    H = G.copy()
    H.remove_nodes_from(uv)
    leaves = [max(G) + 1 + i for i in range(4)]
    H.add_edges_from(zip(roots, leaves))
    return H, roots, leaves

def formula(H):
    E = sorted(edge(*e) for e in H.edges)
    ix = {e: i for i, e in enumerate(E)}
    def var(i, c):
        return 6*i + c + 1
    cnf = []
    for i in range(len(E)):
        row = [var(i, c) for c in range(6)]
        cnf.append(row)
        cnf.extend([-a, -b] for a, b in combinations(row, 2))
    L = nx.line_graph(H)
    for e in L:
        i = ix[edge(*e)]
        for f, d in nx.single_source_shortest_path_length(L, e, cutoff=2).items():
            j = ix[edge(*f)]
            if i < j:
                cnf.extend([-var(i, c), -var(j, c)]
                           for c in range(0 if d == 1 else 2, 6))
    return E, ix, var, cnf

def check(H, E, coloring):
    for c in range(6):
        M = [e for e, k in zip(E, coloring) if k == c]
        endpoints = {v for e in M for v in e}
        assert len(endpoints) == 2*len(M)
        if c >= 2:
            assert H.subgraph(endpoints).number_of_edges() == len(M)

allbad = []
for name, G in partners:
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    na, reps = deletion_orbits(G)
    print(name, "automorphisms", na, "edge orbits", reps, flush=True)
    tested = bad = labeledbad = 0
    sample = None
    for uv, multiplicity in reps:
        H, roots, leaves = fragment(G, uv)
        E, ix, var, cnf = formula(H)
        with Minisat22(bootstrap_with=cnf) as solver:
            # Three partitions into pairs suffice: endpoint reversals and
            # swapping the two old host edges are present in the profile domain.
            for order in [(0,1,2,3), (0,2,1,3), (0,3,1,2)]:
                rr = [roots[i] for i in order]
                ll = [leaves[i] for i in order]
                terms = {}
                for k, (r, leaf) in enumerate(zip(rr, ll)):
                    for c, a, b in single:
                        for mask in (a, b):
                            terms[k, c, mask] = (
                                [var(ix[edge(r, leaf)], c)] +
                                [-var(ix[edge(r, w)], s) for w in H[r] if w != leaf
                                 for s in range(2, 6) if mask & (1 << s)])
                for p, q, n in maxreps:
                    ports = [(p[0], p[1]), (p[0], p[2]),
                             (q[0], q[1]), (q[0], q[2])]
                    assumptions = [x for k, (c, mask) in enumerate(ports)
                                   for x in terms[k, c, mask]]
                    tested += 1
                    if not solver.solve(assumptions=assumptions):
                        bad += 1
                        labeledbad += n*multiplicity
                        allbad.append((name, uv, order, p, q, n))
                        continue
                    m = set(x for x in solver.get_model() if x > 0)
                    assert all((abs(x) in m) == (x > 0) for x in assumptions)
                    coloring = [next(c for c in range(6) if var(i,c) in m)
                                for i in range(len(E))]
                    check(H, E, coloring)
                    if sample is None and p[0] >= 2 and q[0] >= 2 and p[0] != q[0]:
                        sample = (uv, rr, ll, p, q, ''.join(map(str, coloring)))
    print(name, "tested maximal representatives", tested, "failed", bad,
          "failed labeled (sum over edges and 3 root partitions)", labeledbad,
          "sample (deletion, roots, leaves, profiles, lex coloring)", sample,
          flush=True)
print("failures by partner/deletion:",
      sorted(Counter((z[0],z[1]) for z in allbad).items()))
print("first failed profiles (masks use bit 1<<color):", allbad[:12])
```
