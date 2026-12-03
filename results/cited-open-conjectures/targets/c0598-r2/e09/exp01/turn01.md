```python
from collections import Counter
from itertools import product

# 0 = neither endpoint, 1 = u only, 2 = v only, 3 = both.
# Entrances 0 and 1 are the distinguished, oriented seeds.
# M marks entrances with NONEMPTY footprint in H.
#
# Pruning lemma: if p-q-z is induced, p,q are anticomplete to H,
# and T=N_H(z) is nonempty, then every a in T is uniform on every
# component B of H-T: a mixed edge bc would give p,q,z,a,b,c.
# Fix cops at g,z. If the robber is in H-T, choose an a adjacent
# to their component; the third cop walks to a and dominates it.
# If the robber is on the isolated edge, the third cop handles it.
# Thus this pruning excludes only three-cop wins or induced P6s.
#
# Also a singleton footprint {a} suffices to win: hold g,a. Every
# component B of H-N_H[a] has a neighbor q in N_H(a), and q is
# complete to B, since otherwise g,z,a,q,b,c is an induced P6.

hist = Counter()
capacity = Counter()
survivors = []
for tail in product(range(4), repeat=5):
    ends = (1, 2) + tail
    for M in range(1, 128):  # M=0 disconnects H
        Z = tuple(i for i in range(7) if M >> i & 1)
        E = tuple(i for i in range(7) if not (M >> i & 1))
        hist["seeded endpoint/footprint-support assignments"] += 1

        # The edge uv itself provides p,q if z distinguishes u,v.
        if any(ends[z] in (1, 2) for z in Z):
            continue
        hist["after testing uv"] += 1
        assert 0 in E and 1 in E

        # A={g,u,v} union E is connected: g sees E, and the two
        # empty seeds join E to u and v. Every z sees g, so unless
        # z sees ALL of A some edge of A provides the forbidden p,q.
        if any(ends[z] != 3 for z in Z):
            continue
        hist["after forcing Z complete to A"] += 1

        # Minimum degrees; unspecified entrance-entrance edges
        # can only increase these. Room counts H-neighbors per z.
        room = 7 - (3 + len(E))
        if room < 1:
            continue
        if any(1 + sum(bool(t & side) for t in ends) > 7 for side in (1, 2)):
            continue
        if any(1 + ends[e].bit_count() + len(Z) > 7 for e in E):
            continue
        capacity[(len(E), len(Z), room)] += 1
        if room < 2:
            continue
        survivors.append((ends, M, room))

print("Counts on labelled interfaces (not counts of residual graphs):")
for key, value in hist.items():
    print(key, value)
print("(empty, nonempty, maximum footprint size) before singleton prune:",
      sorted(capacity.items()))
print("After singleton prune:", survivors)

# Reconstruct all still-possible edges outside H for the surviving
# assignment. Reserve two degrees at each z for its footprint.
from itertools import combinations
import networkx as nx

for ends, M, room in survivors:
    E = [i for i in range(7) if not (M >> i & 1)]
    Z = [i for i in range(7) if M >> i & 1]
    g, u, v = 7, 8, 9
    A = [g, u, v] + E
    J = nx.Graph()
    J.add_edges_from([(u, v)] + [(g, i) for i in range(7)])
    J.add_edges_from((i, w) for i, t in enumerate(ends)
                     for side, w in [(1, u), (2, v)] if t & side)
    J.add_edges_from(product(E, Z))
    spare = {i: 7 - J.degree(i) - 2 * (i in Z) for i in J}
    assert min(spare.values()) >= 0
    optional = [(i, j) for i, j in combinations(range(7), 2)
                if not J.has_edge(i, j) and spare[i] and spare[j]]
    print("optional entrance edges:", optional, "spare degrees:", spare)
    print("A is C5:", nx.is_isomorphic(J.subgraph(A), nx.cycle_graph(5)),
          "Z independent:", J.subgraph(Z).number_of_edges() == 0,
          "Z complete to A:", all(J.has_edge(z, a) for z in Z for a in A))
    print("order after keeping one representative of A:", 13 + len(Z) + 1)
```
