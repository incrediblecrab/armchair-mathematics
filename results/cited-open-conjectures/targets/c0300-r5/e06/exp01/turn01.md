```python
from itertools import combinations
from collections import Counter, defaultdict
import networkx as nx

# Edge bit i, 8+i, 16+i denotes an outer edge, spoke, inner edge respectively.
E = ([(i, (i+1) % 8) for i in range(8)] +
     [(i, 8+i) for i in range(8)] +
     [(8+i, 8+(i+2) % 8) for i in range(8)])
T = [(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)] + [
    (i,j) for i in (0,1) for j in (2,3)]

def graph(n, edges):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(edges)
    return g

def edge_masks(edges):
    return [(1 << a) | (1 << b) for a,b in edges]

def vertex_masks(n,k):
    for s in combinations(range(n),k):
        yield sum(1 << v for v in s)

def internal(s, em):
    return sum(1 << i for i,e in enumerate(em) if s & e == e)

em = edge_masks(E)
seven = {internal(s,em) for s in vertex_masks(16,7)}
assert 0 not in seven
six = [(s,internal(s,em)) for s in vertex_masks(16,6)]
assert any(c == 0 for s,c in six)
# A deletion D is legal iff no seven-vertex set loses all its internal edges.
minimal = []
for c in sorted(seven, key=lambda x:(x.bit_count(),x)):
    if not any((c & d) == d for d in minimal):
        minimal.append(c)
by_bit = [[c for c in minimal if c >> i & 1] for i in range(24)]
legal = []
def visit(d, start):
    legal.append(d)
    for i in range(start,24):
        q = d | (1 << i)
        if all((q & c) != c for c in by_bit[i]):
            visit(q, i+1)
visit(0,0)

def remaining(d):
    return [e for i,e in enumerate(E) if not d >> i & 1]
ring = graph(16,E)
edge_index = {tuple(sorted(e)):i for i,e in enumerate(E)}
auts = []
for f in nx.isomorphism.GraphMatcher(ring,ring).isomorphisms_iter():
    auts.append([1 << edge_index[tuple(sorted((f[a],f[b])))] for a,b in E])
def orbit(d):
    bits = [i for i in range(24) if d >> i & 1]
    return {sum(p[i] for i in bits) for p in auts}
seen = set()
buckets = defaultdict(list)
for d in sorted(legal):
    if d in seen:
        continue
    seen.update(orbit(d))
    g = graph(16,remaining(d))
    key = (d.bit_count(), tuple(sorted(dict(g.degree()).values())),
           nx.weisfeiler_lehman_graph_hash(g))
    if not any(nx.is_isomorphic(g,h) for _,h in buckets[key]):
        buckets[key].append((d,g))
reps = sorted((d for bucket in buckets.values() for d,_ in bucket))
tet = edge_masks(T)
tile_rows = [s for s in vertex_masks(8,3) if not internal(s,tet)]
assert not any(not internal(s,tet) for s in vertex_masks(8,4))

print("tile maximum rows:",len(tile_rows),tile_rows)
print("minimal forbidden deletions by size:",sorted(Counter(c.bit_count() for c in minimal).items()))
print("labelled tight deletions by size:",sorted(Counter(d.bit_count() for d in legal).items()))
print("ring automorphisms:",len(auts),"nonisomorphic tight patches:",len(reps))
print("nonisomorphic patches by deletion size:",sorted(Counter(d.bit_count() for d in reps).items()))
print("representative deletion masks (hex):", [hex(d) for d in reps][:150])
profiles = Counter()
for d in reps:
    g = graph(16,remaining(d))
    deg = dict(g.degree())
    profiles[(min(deg.values()),sum(v==2 for v in deg.values()),
              sum(c & ~d == 0 for s,c in six))] += 1
print("(minimum degree, number of degree-2 vertices, maximum-row count):multiplicity",
      sorted(profiles.items())[:150])
```
