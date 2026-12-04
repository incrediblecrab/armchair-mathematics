```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import networkx as nx

def adjmasks(G):
    return [sum(1 << v for v in G[u]) for u in range(len(G))]

def independent_masks(adj):
    sets = [0]
    for v, neighbors in enumerate(adj):
        sets += [s | (1 << v) for s in sets if not (s & neighbors)]
    return sets

# Deleting vertex 7 from any eligible core leaves a seven-vertex atlas graph.
cores = []
for H in nx.graph_atlas_g():
    if len(H) != 7 or max(dict(H.degree()).values()) > 3 or any(nx.triangles(H).values()):
        continue
    a = adjmasks(H)
    if max(s.bit_count() for s in independent_masks(a)) > 3:
        continue
    for nb in independent_masks(a):
        if nb.bit_count() > 3 or any(nb >> i & 1 and H.degree(i) == 3 for i in range(7)):
            continue
        G = H.copy()
        G.add_node(7)
        G.add_edges_from((7, i) for i in range(7) if nb >> i & 1)
        if max(s.bit_count() for s in independent_masks(adjmasks(G))) != 3:
            continue
        if nx.check_planarity(G)[0] and not any(nx.is_isomorphic(G, K) for K in cores):
            cores.append(G)

print("Core representatives (vertices 0..7):", [sorted(K.edges()) for K in cores], flush=True)

# Leaf permutations preserving the two claws, allowing the claws to swap.
leaf_group = []
for p, q, swap in product(permutations(range(3)), permutations(range(3)), range(2)):
    leaf_group.append(tuple(i + 3*swap for i in p) +
                      tuple(i + 3*(1-swap) for i in q) + (6,))  # 6 means unattached

cross_pairs = list(product(range(3), range(3, 6)))
cross_seen = set()
patterns = []
for mask in range(512):
    E = frozenset(e for i, e in enumerate(cross_pairs) if mask >> i & 1)
    if E in cross_seen or any(sum(v in e for e in E) > 2 for v in range(6)):
        continue
    stabilizer = []
    for p in leaf_group:
        image = frozenset(tuple(sorted((p[u], p[v]))) for u, v in E)
        cross_seen.add(image)
        if image == E:
            stabilizer.append(p)
    patterns.append((E, stabilizer))

counts = Counter()
by_core = []
by_edges = Counter()
weights = Counter()
pair_witness_counts = Counter()
first_hit = None

for K in cores:
    local = Counter()
    ports = [v for v in range(8) if K.degree(v) < 3]
    assert all(K.degree(v) == 2 for v in ports)  # each has exactly one free incidence
    autos = nx.algorithms.isomorphism.GraphMatcher(K, K).isomorphisms_iter()
    port_group = {tuple(ports.index(a[v]) for v in ports) for a in autos}
    core_sets = independent_masks(adjmasks(K))
    best = []
    for allowed in range(256):
        sets = [s for s in core_sets if s & ~allowed == 0]
        k = max(s.bit_count() for s in sets)
        best.append((k, [s for s in sets if s.bit_count() == k]))

    for E, stabilizer in patterns:
        outer = nx.empty_graph(8)  # local 0,1 are x,y; local 2..7 are the leaves
        outer.add_edges_from((i // 3, 2+i) for i in range(6))
        outer.add_edges_from((2+i, 2+j) for i, j in E)
        outer_sets = sorted(independent_masks(adjmasks(outer)), key=int.bit_count, reverse=True)
        cap = [3 - outer.degree(2+i) for i in range(6)]
        seen = set()

        for t in product(range(7), repeat=len(ports)):
            if t in seen or any(t.count(i) > cap[i] for i in range(6)):
                continue
            if any(t[i] == t[j] != 6 and K.has_edge(ports[i], ports[j])
                   for i, j in combinations(range(len(ports)), 2)):
                continue
            for g in port_group:
                ordered = tuple(t[i] for i in g)
                seen.update(tuple(p[i] for i in ordered) for p in stabilizer)
            local["legal_marked_orbits"] += 1

            blocked = [0]*6
            for v, i in zip(ports, t):
                if i < 6:
                    blocked[i] |= 1 << v
            allowed = [255]*64
            for s in range(1, 64):
                b = s & -s
                allowed[s] = allowed[s ^ b] & ~blocked[b.bit_length()-1]

            # For each outer independent set, optimize exactly over the remaining core.
            tight_outer = []
            for s in outer_sets:
                a, completions = best[allowed[s >> 2]]
                size = s.bit_count() + a
                if size > 6:
                    break
                if size == 6:
                    tight_outer.append((s, completions))
            else:
                if not tight_outer:
                    continue
                local["alpha_6"] += 1
                G = K.copy()
                G.add_nodes_from(range(8, 16))
                G.add_edges_from((8+u, 8+v) for u, v in outer.edges())
                G.add_edges_from((v, 10+i) for v, i in zip(ports, t) if i < 6)
                planar, embedding = nx.check_planarity(G)
                if not planar:
                    continue
                local["planar_alpha_6"] += 1
                by_edges[G.number_of_edges()] += 1
                maxima = [(s << 8) | c for s, cs in tight_outer for c in cs]
                for z in range(16):
                    if z in (8, 9):
                        continue
                    T = (1 << 8) | (1 << 9) | (1 << z)
                    witnesses = sum((m & T).bit_count() >= 2 for m in maxima)
                    pair_witness_counts[witnesses] += 1
                    local["triples"] += 1
                    if witnesses:
                        # Both centers together leave only the core (alpha 3),
                        # so no maximum set gets all three bonuses.
                        assert all((m & T).bit_count() < 3 for m in maxima)
                        weights[14] += 1
                        continue
                    local["hits"] += 1
                    all_sets = independent_masks(adjmasks(G))
                    val = lambda s: 2*s.bit_count() + (s & T).bit_count()
                    aw = max(map(val, all_sets))
                    weights[aw] += 1
                    if first_hit is None:
                        embedding.check_structure()
                        assert max(map(int.bit_count, all_sets)) == 6
                        assert 8*aw < 3*35
                        first_hit = dict(
                            edges=sorted(G.edges()), clockwise=embedding.get_data(),
                            triple=[8, 9, z], weights=[2 + (T >> i & 1) for i in range(16)],
                            alpha_w=aw, maximizing_set=[
                                i for i in range(16) if max(all_sets, key=val) >> i & 1],
                            independent_sets_by_weight=dict(sorted(Counter(map(val, all_sets)).items())))
    by_core.append(dict(local))
    counts.update(local)

print("Cross-edge pattern orbits:", len(patterns))
print("Counts by core:", by_core)
print("Totals (isomorphisms preserve the unordered center pair):", dict(counts))
print("Planar tight marked orbits by edge count:", dict(sorted(by_edges.items())))
print("Triple tests by exact maximum independent-set weight:", dict(sorted(weights.items())))
print("Triple tests by number of maximum sets meeting the triple at least twice:",
      dict(sorted(pair_witness_counts.items())))
print("First counterexample:", first_hit)
```
