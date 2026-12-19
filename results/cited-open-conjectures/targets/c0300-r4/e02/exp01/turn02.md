```python
from collections import Counter
from itertools import combinations, permutations, product
import networkx as nx

def independent_masks(G):
    sets = [0]
    for v in sorted(G):
        N = sum(1 << u for u in G[v])
        sets += [s | (1 << v) for s in sets if not s & N]
    return sets

H = nx.Graph([(0,2),(0,4),(0,5),(1,4),(1,7),
              (2,3),(2,7),(3,6),(5,6),(5,7)])
ports = sorted(v for v in H if H.degree(v) == 2)
core_sets = independent_masks(H)
profile = {}
for s in core_sets:
    m = sum(1 << i for i,v in enumerate(ports) if s >> v & 1)
    profile[m] = max(profile.get(m, 0), s.bit_count())
print("maximum core sets meeting exactly one port:",
      {v: [tuple(u for u in range(8) if s >> u & 1) for s in core_sets
           if s.bit_count() == 3 and [u for u in ports if s >> u & 1] == [v]]
       for v in ports})

# Orbit sizes count labeled cross-edge sets; all port attachments are
# enumerated for each representative, including leaving a port unused.
cross = list(product(range(3), range(3,6)))
perms = [tuple((i + swap) % 6 for i in p + q)
         for p in permutations(range(3)) for q in permutations(range(3,6))
         for swap in (0,3)]
orbits = Counter()
for m in range(512):
    E = [e for j,e in enumerate(cross) if m >> j & 1]
    if any(sum(v in e for e in E) > 2 for v in range(6)):
        continue
    key = min(tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in E))
              for p in perms)
    orbits[key] += 1

counts = Counter()
tight_tests = 0
hits = 0
adjacent_ports = [(i,j) for i,j in combinations(range(4),2)
                  if H.has_edge(ports[i],ports[j])]
for E, mult in sorted(orbits.items()):
    C = nx.Graph()
    C.add_edges_from([(6,i) for i in range(3)] + [(7,i) for i in range(3,6)] + list(E))
    if not nx.check_planarity(C)[0]:
        continue
    capacity = [3 - C.degree(v) for v in range(6)]
    claw_sets = independent_masks(C)
    # Both centers remain available for every forbidden-leaf mask.
    claw_opt = [max(s.bit_count() for s in claw_sets if not s & m) for m in range(64)]
    base = nx.disjoint_union(H.subgraph([]), nx.empty_graph(16))
    base.add_edges_from(H.edges())
    base.add_edges_from((8+u,8+v) for u,v in C.edges())
    for a in product(range(7), repeat=4):  # 6 means unattached
        if any(a.count(v) > capacity[v] for v in range(6)):
            continue
        if any(a[i] == a[j] != 6 for i,j in adjacent_ports):
            continue
        G = base.copy()
        G.add_edges_from((v,8+t) for v,t in zip(ports,a) if t != 6)
        if not nx.check_planarity(G)[0]:
            continue
        touch = [0]*16
        for m in range(1,16):
            b = m & -m
            t = a[b.bit_length()-1]
            touch[m] = touch[m ^ b] | ((1 << t) if t != 6 else 0)
        alpha = max(size + claw_opt[touch[m]] for m,size in profile.items())
        counts[alpha] += mult
        if alpha != 6:
            continue
        sets = independent_masks(G)
        maxima = [s for s in sets if s.bit_count() == 6]
        assert max(s.bit_count() for s in sets) == alpha
        for z in range(14):
            T = (14,15,z)
            mask = sum(1 << v for v in T)
            tight_tests += mult
            if all((s & mask).bit_count() <= 1 for s in maxima):
                hits += mult
                M = max(2*s.bit_count() + (s & mask).bit_count() for s in sets)
                print("HIT", sorted(tuple(sorted(e)) for e in G.edges()), T,
                      "weighted maximum", M, "8M vs 3W", 8*M, 3*(32+3))
                raise SystemExit
print("order 16 planar labeled completions by exact alpha:", dict(sorted(counts.items())))
print("tight third-vertex tests:", tight_tests, "hits:", hits)
```
