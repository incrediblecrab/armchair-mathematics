```python
from collections import Counter, deque
from itertools import combinations, permutations, product
import networkx as nx

K = nx.Graph([(0,2),(0,4),(0,5),(1,4),(1,7),
              (2,3),(2,7),(3,6),(5,6),(5,7)])
ports = sorted(v for v in K if K.degree(v) < 3)
core_triples = [s for s in combinations(range(8), 3)
                if all(not K.has_edge(u,v) for u,v in combinations(s, 2))]
print("Ports:", ports)
print("Independent core triples disjoint from each deleted port pair:",
      {p: [s for s in core_triples if set(p).isdisjoint(s)] for p in combinations(ports, 2)})

base = K.copy()
A, B = (10,11,12), (13,14,15)
base.add_edges_from((8,v) for v in A)
base.add_edges_from((9,v) for v in B)
optional = list(product(ports, A+B)) + list(product(A, B))
index = {e:i for i,e in enumerate(optional)}

# Start with no optional edges. Add one legal edge at a time; mark all
# relabelings of each new state before enqueueing its representative.
maps = set()
for g in nx.algorithms.isomorphism.GraphMatcher(K,K).isomorphisms_iter():
    for P,Q in ((A,B),(B,A)):
        for p,q in product(permutations(P),permutations(Q)):
            h = {**g, **dict(zip(A+B,p+q))}
            maps.add(tuple(1 << index[tuple(sorted((h[u],h[v])))] for u,v in optional))

def orbit(mask):
    selected = [i for i in range(len(optional)) if mask >> i & 1]
    return {sum(m[i] for i in selected) for m in maps}

def stable_sets(G):
    sets = [0]
    for v in range(len(G)):
        nbs = sum(1 << u for u in G[v])
        sets.extend([s | (1 << v) for s in sets if not s & nbs])
    return sets

seen, queue = {0}, deque([0])
profile, labeled = Counter(), Counter()
smallest = None
while queue:
    mask = queue.popleft()
    G = base.copy()
    G.add_edges_from(e for i,e in enumerate(optional) if mask >> i & 1)
    planar = nx.check_planarity(G)[0]
    I = stable_sets(G)
    alpha = max(map(int.bit_count,I))
    profile[(planar,alpha)] += 1
    labeled[(planar,alpha)] += len(orbit(mask))
    if planar and (smallest is None or alpha < smallest[0]):
        smallest = (alpha, sorted(G.edges()), [v for v in G if max(I,key=int.bit_count) >> v & 1])

    # The center opposite these leaves and all three leaves form a 4-set.
    # Choose the leaf side blocking fewer core vertices and extend in the core.
    blocked = [set().union(*(set(G[v]) & set(ports) for v in side)) for side in (A,B)]
    side = min(range(2), key=lambda j: len(blocked[j]))
    assert len(blocked[side]) <= 2
    triple = next(s for s in core_triples if blocked[side].isdisjoint(s))
    witness = triple + (A,B)[side] + ((9,8)[side],)
    assert len(set(witness)) == 7 and all(not G.has_edge(i,j) for i,j in combinations(witness,2))

    for i,(u,v) in enumerate(optional):
        child = mask | (1 << i)
        if child in seen or G.degree(u) == 3 or G.degree(v) == 3:
            continue
        if any(G.has_edge(v,w) for w in G[u]):
            continue
        images = orbit(child)
        assert not (images & seen)
        seen.update(images)
        queue.append(child)

print("Marked orbits by (planar, alpha):", sorted(profile.items()))
print("Labeled extensions of fixed core and claws by (planar, alpha):", sorted(labeled.items()))
print("Total orbits, total labeled, distinct masks:", sum(profile.values()), sum(labeled.values()), len(seen))
print("Minimum planar example (alpha, edges, attaining set):", smallest)
```
