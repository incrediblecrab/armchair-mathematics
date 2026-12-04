```python
import itertools
from collections import Counter
from functools import lru_cache

import networkx as nx
from pysat.solvers import Solver

# Labels 0..67 are exactly the positive-weight support. In cap r, labels
# t..t+5 are columns 1,2,3 of rings 1,2; the three selected path interiors
# follow in the order R_1[1], R_2[2], D_0[3], each in its stated direction.
F = nx.Graph()
fresh = itertools.count(68)
for r in range(2):
    t = 4 + 32*r
    rings = [[(j+r) % 4 for j in range(4)]]
    rings += [[next(fresh)] + list(range(t+3*i, t+3*i+3)) for i in range(2)]
    def path(u, v, length, start=None):
        interior = ([next(fresh) for _ in range(length-1)] if start is None
                    else list(range(start, start+length-1)))
        nx.add_path(F, [u, *interior, v])
    for i, lengths in enumerate(((1,1,1,1), (11,11,3,3), (11,1,11,3))):
        for j, length in enumerate(lengths):
            start = {(1,1): t+6, (2,2): t+16}.get((i,j))
            path(rings[i][j], rings[i][(j+1)%4], length, start)
    for i, lengths in enumerate(((3,2,1,5), (1,1,11,1))):
        for j, length in enumerate(lengths):
            path(rings[i][j], rings[i+1][j], length)
    for i, lengths in enumerate(((9,1,11,7), (1,1,1,9))):
        for j, length in enumerate(lengths):
            path(rings[i][(j+1)%4], rings[i+1][j], length,
                 t+26 if (i,j) == (0,3) else None)
    F.add_edge(rings[2][1], rings[2][3])

H = F.subgraph(range(68)).copy()
assert set(H) == set(range(68))
assert (len(F), F.number_of_edges()) == (210,244)

def parity_distances(G):
    D = nx.Graph()
    D.add_nodes_from((v,p) for v in G for p in (0,1))
    for u,v in G.edges:
        D.add_edge((u,0),(v,1))
        D.add_edge((u,1),(v,0))
    return {u: dict(nx.single_source_shortest_path_length(D,(u,0))) for u in G}

def odd_girth(d):
    return min(d[u].get((u,1), float("inf")) for u in d)

dist = parity_distances(H)
for name,G,d in (("control",F,parity_distances(F)), ("support",H,dist)):
    planar, emb = nx.check_planarity(G)
    assert planar
    emb.check_structure()
    seen = set()
    faces = [len(emb.traverse_face(u,v,seen)) for u in emb
             for v in emb[u] if (u,v) not in seen]
    print(name, "n,m,odd_girth", len(G), G.number_of_edges(), odd_girth(d),
          "one_embedding_face_lengths", sorted(Counter(faces).items()), flush=True)
assert odd_girth(dist) >= 13

def bit(v): return 1 << v
def members(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mis_oracle(G):
    adj = [sum(bit(v) for v in G[u]) for u in range(len(G))]
    @lru_cache(None)
    def mis(m):
        if not m: return 0
        best_d = -1
        for v in members(m):
            d = (adj[v] & m).bit_count()
            if d <= 1:
                return bit(v) | mis(m & ~(bit(v) | adj[v]))
            if d > best_d: best_d, pivot = d, v
        v = pivot
        a = bit(v) | mis(m & ~(bit(v) | adj[v]))
        b = mis(m ^ bit(v))
        return a if a.bit_count() >= b.bit_count() else b
    return mis

full = bit(68)-1
mis = mis_oracle(H)
I0 = list(members(mis(full)))
assert H.subgraph(I0).number_of_edges() == 0 and len(I0) == 31
print("alpha_support", len(I0), "witness", I0, flush=True)

# Pairwise planarity is tested without fixing an embedding: subdividing
# the added edge once gives the corresponding two-spoke graph.
compat = nx.Graph()
compat.add_nodes_from(H)
chords = []
pair_counts = Counter()
for u,v in itertools.combinations(range(68),2):
    spokes_ok = dist[u].get((v,1), 1000) > 9
    chord_ok = not H.has_edge(u,v) and dist[u].get((v,0), 1000) > 10
    pair_counts["spoke_pairs_after_parity"] += spokes_ok
    pair_counts["old_nonedges_after_parity"] += chord_ok
    if not (spokes_ok or chord_ok): continue
    assert not H.has_edge(u,v)
    H.add_edge(u,v)
    planar = nx.check_planarity(H)[0]
    H.remove_edge(u,v)
    if planar and spokes_ok: compat.add_edge(u,v)
    if planar and chord_ok: chords.append((u,v))
print(dict(pair_counts), "legal_spoke_pairs", compat.number_of_edges(),
      "individually_legal_old_chords", len(chords), chords, flush=True)

def search(allow_chords):
    edges = [(i,68) for i in range(68)] + (chords if allow_chords else [])
    var = {e:i+1 for i,e in enumerate(edges)}
    cuts = Counter()
    with Solver(name="g3") as sat:
        sat.add_clause([len(edges), -len(edges)])
        for u,v in nx.non_edges(compat):
            sat.add_clause([-(u+1), -(v+1)])
        while sat.solve():
            selected = [edges[i-1] for i in sat.get_model() if 1 <= i <= len(edges)]
            spokes = {u for u,v in selected if v == 68}
            old = [(u,v) for u,v in selected if v != 68]
            J = H.copy()
            J.add_edges_from(old)
            oracle = mis_oracle(J) if old else mis
            I = set(members(oracle(full ^ sum(bit(u) for u in spokes))))
            if len(I) >= 31:
                assert len(I) == 31 and J.subgraph(I).number_of_edges() == 0
                clause = [var[(u,68)] for u in sorted(I)]
                if allow_chords:
                    clause.extend(var[e] for e in chords if set(e) <= I)
                sat.add_clause(clause)
                cuts["independent_32"] += 1
                continue
            J.add_node(68)
            J.add_edges_from((u,68) for u in spokes)
            if old:
                d = parity_distances(J)
                g = odd_girth(d)
                if g < 13:
                    u = next(u for u in J if d[u].get((u,1)) == g)
                    # Backtrack in the parity lift from (u,1) to (u,0).
                    w,p = u,1
                    walk = []
                    for length in range(g,0,-1):
                        z = next(z for z in J[w] if d[u].get((z,p^1)) == length-1)
                        walk.append(tuple(sorted((w,z))))
                        w,p = z,p^1
                    bad = set(walk).intersection(selected)
                    assert bad
                    sat.add_clause([-var[e] for e in sorted(bad)])
                    cuts["short_odd_cycle"] += 1
                    continue
            planar, emb = nx.check_planarity(J)
            if not planar:
                _, K = nx.check_planarity(J, counterexample=True)
                bad = [e for e in selected if K.has_edge(*e)]
                assert bad
                sat.add_clause([-var[e] for e in bad])
                cuts["kuratowski"] += 1
                continue
            emb.check_structure()
            g = odd_girth(parity_distances(J))
            indep = list(members(mis_oracle(J)(bit(69)-1)))
            assert g >= 13 and J.subgraph(indep).number_of_edges() == 0
            assert 5*69 > 11*len(indep)
            print("HIT", "selected", selected, "odd_girth", g, "alpha", len(indep),
                  "independent_set", indep, "W", 69, "cuts", dict(cuts))
            print("edges", sorted(tuple(sorted(e)) for e in J.edges))
            print("rotation", {v:list(emb.neighbors_cw_order(v)) for v in sorted(J)})
            return True
    print("UNSAT", "allow_chords", allow_chords, "cuts", dict(cuts), flush=True)
    return False

hit = search(False)
if not hit:
    if chords:
        hit = search(True)
    else:
        print("Chord fallback exhausted: every individual old nonedge already fails.")
if not hit and compat.number_of_edges() < 500:
    # Independent exhaustive census of spoke sets, including the empty set.
    eligible = Counter({(0,31):1})
    joint_nonplanar = Counter()
    for S in nx.enumerate_all_cliques(compat):
        if len(S) >= 3:
            J = H.copy()
            J.add_edges_from((u,68) for u in S)
            if not nx.check_planarity(J)[0]:
                joint_nonplanar[len(S)] += 1
                continue
        a = mis(full ^ sum(bit(u) for u in S)).bit_count()
        eligible[len(S),a] += 1
    print("eligible_counts_by_(spokes,alpha_H_minus_S)", sorted(eligible.items()))
    print("pairwise_compatible_but_jointly_nonplanar", sorted(joint_nonplanar.items()))
```
