```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

# Seek one rejection certificate per quotient that works for ALL its flags:
# an odd class slice isolated in S even in the largest G, and an explicit
# six-matching outside S even in the smallest G.
cap = (2, 3, 4, 4, 5, 6)
I = range(6)
pairs = list(combinations(I, 2))
V = [(i, a) for i in I for a in range(cap[i])]
halves = [s for s in product(*(range(c + 1) for c in cap)) if sum(s) == 12]

def outside_matching(G, s):
    T = [v for v in V if v[1] >= s[v[0]]]
    M = nx.max_weight_matching(G.subgraph(T), maxcardinality=True)
    if len(M) != 6:
        return None
    assert {v for e in M for v in e} == set(T)
    return sorted(tuple(sorted((u[0], v[0]))) for u, v in M)

quotients, cover, cert = [], Counter(), {}
for edges in combinations(pairs, 6):
    Q = nx.Graph()
    Q.add_nodes_from(I)
    Q.add_edges_from(edges)
    if not nx.is_connected(Q):
        continue
    ext = [sum(cap[j] for j in Q[i]) for i in I]
    if max(ext) > 9:
        continue
    optional = {i for i in I if ext[i] + cap[i] - 1 <= 9}
    Gmin = nx.Graph()
    Gmin.add_nodes_from(V)
    Gmin.add_edges_from((u, v) for u, v in combinations(V, 2)
                        if (u[0] == v[0] and u[0] not in optional) or
                           (u[0] != v[0] and not Q.has_edge(u[0], v[0])))
    h = len(quotients)
    quotients.append((edges, optional, Gmin))
    for s in halves:
        centers = [i for i in I if s[i] % 2 and
                   all(j == i or s[j] == 0 or Q.has_edge(i, j) for j in I)]
        if not centers:
            continue
        M = outside_matching(Gmin, s)
        if M is not None:
            cert[h, s] = (centers, M)
            cover[s] |= 1 << h

# Compress the certificates by reusing the same occupancy across quotients.
by_mask = {}
for s, mask in sorted(cover.items(), key=lambda p: sum(x > 0 for x in p[0])):
    by_mask.setdefault(mask, s)
solutions = {0: ()}
goal = 0
for mask, s in by_mask.items():
    goal |= mask
    for old, chosen in list(solutions.items()):
        new = old | mask
        if new not in solutions or len(chosen) + 1 < len(solutions[new]):
            solutions[new] = chosen + (s,)

print("quotients with an odd-slice certificate:", goal.bit_count(), "/", len(quotients))
print("flagged graphs covered:", sum(2**len(opt) for h, (_, opt, _) in
                                      enumerate(quotients) if goal >> h & 1))
print("minimum number of distinct occupancy vectors for this coverage:", len(solutions[goal]))
used = 0
for s in solutions[goal]:
    group = [h for h in range(len(quotients)) if (cover[s] & ~used) >> h & 1]
    used |= cover[s]
    common = quotients[group[0]][2].copy()
    for h in group[1:]:
        common = nx.intersection(common, quotients[h][2])
    M = outside_matching(common, s)
    print("S =", s, "common outside matching (class pairs):", M)
    for h in group:
        edges, opt, _ = quotients[h]
        centers, individual = cert[h, s]
        print("  Q =", " ".join(f"{i}{j}" for i, j in edges),
              "odd class =", centers[0], "flag choices =", 2**len(opt),
              "outside matching =", individual if M is None else "common")
```
