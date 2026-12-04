```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

Q = nx.Graph()
for i in range(7):
    Q.add_edges_from([(i, (i+1) % 7), (i, 7+i), (7+i, 7+(i+2) % 7)])
Q.remove_node(9)
Q.remove_edge(0, 1)

def mask(xs):
    return sum(1 << x for x in xs)

def vertices(m):
    return tuple(i for i in range(14) if m >> i & 1)

def powerset(xs):
    return (s for k in range(len(xs)+1) for s in combinations(xs, k))

def cofacial(G, s):
    H = G.copy()
    H.add_node(14)
    H.add_edges_from((14, x) for x in s)
    return nx.check_planarity(H)[0]

def profile(G):
    ports = tuple(x for x in sorted(G) if G.degree(x) < 3)
    ind = [mask(s) for s in powerset(sorted(G))
           if all(not G.has_edge(x, y) for x, y in combinations(s, 2))]
    alpha = max(m.bit_count() for m in ind)
    top = [m for m in ind if m.bit_count() == alpha]
    face = [mask(s) for s in powerset(ports) if cofacial(G, s)]
    # Two opposite centers and all three leaves form an independent five-set
    # outside the core. Its core neighbors must meet every independent core five-set.
    five = [m for m in ind if m.bit_count() == 5]
    hit = [t for t in face if t.bit_count() <= 6 and all(t & m for m in five)]
    minimal = [t for t in hit if not any(u != t and u & t == u for u in hit)]
    return ports, alpha, len(top), face, hit, minimal

P, a, n, face, hit, minimal = profile(Q)
print("Q: planar, alpha, number of maximum sets, ports:",
      nx.check_planarity(Q)[0], a, n, P)
print("Q: maximal cofacial port sets:",
      [vertices(t) for t in face if not any(t != u and t & u == t for u in face)])
print("Q: minimal cofacial transversals for the disjoint claw in the shared-leaf branch:",
      list(map(vertices, minimal)))

classes = []
for v in sorted(Q):
    H = Q.copy()
    H.remove_node(v)
    for K, vs in classes:
        if nx.is_isomorphic(H, K):
            vs.append(v)
            break
    else:
        classes.append((H, [v]))

for H, vs in classes:
    P, a, n, face, hit, minimal = profile(H)
    caps = {x: 3 - H.degree(x) for x in P}
    def fits(ts):
        return all(sum((t >> x) & 1 for t in ts) <= caps[x] for x in P)
    # The claws are interchangeable; count sorted triples, permitting repeated
    # neighborhoods only when the core has sufficient degree slots.
    triples = [(r, s, t) for r in hit for s in hit if r <= s and fits((r,s))
               for t in hit if s <= t and fits((r,s,t))]
    print("delete", vs, "alpha/max-sets", (a,n), "port capacities", caps,
          "minimal transversals", list(map(vertices, minimal)),
          "cofacial transversal triples by total distinct claw-port incidences",
          dict(sorted(Counter(sum(x.bit_count() for x in z) for z in triples).items())))
```

