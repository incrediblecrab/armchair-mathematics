```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import networkx as nx

H = nx.Graph([
    (0,1),(0,3),(0,8),(1,2),(1,10),(2,3),(2,9),(3,11),
    (4,5),(4,7),(4,12),(5,6),(5,14),(6,7),(6,13),(7,15),
    (8,9),(10,11),(12,13),(14,15)
])
ports = tuple(sorted(v for v in H if H.degree(v) == 2))

def independent_masks(G):
    sets = [0]
    for v in sorted(G):
        neighbors = sum(1 << u for u in G[v])
        sets += [s | (1 << v) for s in sets if not s & neighbors]
    return sets

def mask(vertices):
    return sum(1 << v for v in vertices)

sets = independent_masks(H)
assert max(map(int.bit_count, sets)) == 6
profiles = {s & mask(ports) for s in sets if s.bit_count() == 6}
splits = []
for labels in product(range(3), repeat=len(ports)):  # unused, left, right
    A, B = (tuple(v for v,t in zip(ports,labels) if t == side) for side in (1,2))
    if all(s & mask(A) and s & mask(B) for s in profiles):
        splits.append((A,B))
print("ordered disjoint port transversals (unused ports allowed):", splits, flush=True)

def attachments(P):
    # Quotient only by permutations of the three leaf labels on this side.
    counts = Counter()
    for a in product(range(3), repeat=len(P)):
        if any(a.count(j) > 2 for j in range(3)):
            continue
        if any(a[i] == a[j] and H.has_edge(P[i], P[j])
               for i,j in combinations(range(len(P)),2)):
            continue
        renumber = {t:i for i,t in enumerate(dict.fromkeys(a))}
        counts[tuple(renumber[t] for t in a)] += 1
    return counts

@lru_cache(None)
def cross_options(left_capacity, right_capacity):
    E = tuple(product(range(3), repeat=2))
    out = []
    for m in range(512):
        F = tuple(E[i] for i in range(9) if m >> i & 1)
        if all(sum(u == j for u,v in F) <= left_capacity[j] and
               sum(v == j for u,v in F) <= right_capacity[j] for j in range(3)):
            out.append(F)
    return out

def analyze(G):
    closed = [(1 << v) | mask(G[v]) for v in range(24)]
    full = (1 << 24) - 1
    @lru_cache(None)
    def opt(s):
        if not s:
            return 0
        bit = s & -s
        return max(opt(s ^ bit), 1 + opt(s & ~closed[bit.bit_length()-1]))
    k = opt(full)
    pairs_hist = Counter()
    if k == 9:
        def compatible(u,v):
            return not (closed[u] >> v & 1) and 2 + opt(full & ~(closed[u] | closed[v])) == k
        assert not compatible(19,23)
        for z in range(24):
            if z in (19,23):
                continue
            c = int(compatible(19,z)) + int(compatible(23,z))
            pairs_hist[c] += 1
            if c == 0:
                T = (19,23,z)
                independent = independent_masks(G)
                assert max(map(int.bit_count, independent)) == k
                M = max(2*s.bit_count() + (s & mask(T)).bit_count() for s in independent)
                print("HIT: edges", sorted(tuple(sorted(e)) for e in G.edges()),
                      "T", T, "alpha", k, "weighted maximum", M,
                      "8M", 8*M, "3W", 3*(48+3), flush=True)
                assert 8*M < 3*(48+3)
                raise SystemExit
    opt.cache_clear()
    return k, pairs_hist

hist = Counter()
thirds = Counter()
nonplanar = 0
for A,B in splits:
    for a,ma in attachments(A).items():
        for b,mb in attachments(B).items():
            base = H.copy()
            base.add_edges_from((19,16+j) for j in range(3))
            base.add_edges_from((23,20+j) for j in range(3))
            base.add_edges_from((v,16+j) for v,j in zip(A,a))
            base.add_edges_from((v,20+j) for v,j in zip(B,b))
            left = tuple(2-a.count(j) for j in range(3))
            right = tuple(2-b.count(j) for j in range(3))
            for F in cross_options(left,right):
                G = base.copy()
                G.add_edges_from((16+i,20+j) for i,j in F)
                assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
                if not nx.check_planarity(G)[0]:
                    nonplanar += ma*mb
                    continue
                k, pair_counts = analyze(G)
                hist[k] += ma*mb
                for c,num in pair_counts.items():
                    thirds[c] += ma*mb*num
print("order 24 after transversal pruning, fixed core and labeled claws:",
      "nonplanar", nonplanar, "planar by exact alpha", sorted(hist.items()))
print("tight third-vertex tests by number of compatible center-third pairs:",
      sorted(thirds.items()), "hits", thirds[0])
```
