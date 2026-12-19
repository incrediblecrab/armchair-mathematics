```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

# Fold the column coordinate modulo 1. Every k-prism construction covers
# this one cell: only the two horizontal joins shift the column on lifting.
G = nx.Graph()
colour = {}
lines = [t for t in combinations(range(1, 8), 3)
         if t[0] ^ t[1] == t[2] and t != (1, 2, 3)]

def base(r, d):
    return 61 * (3*r + d)

for r, d in product(range(2), range(3)):
    b = base(r, d)
    s = r if d == 2 else d
    for p in range(1, 8):
        colour[b+p-1] = (2 if d == 2 and p == r+1 else
                         s if p <= 3 else 1-s)
    for h, line in enumerate(lines):
        o = b + 7 + 9*h
        z = (s, 2, 1-s, s, 3, 1-s, 1-s, s, s)
        colour.update((o+j, c) for j, c in enumerate(z))
        G.add_edges_from((o+j, o+(j+1)%6) for j in range(6))
        for j, p in enumerate(line):
            G.add_edges_from((o+6+j, v) for v in (o+j, o+3+j, b+p-1))

for r in range(2):
    for d, e in combinations(range(3), 2):
        G.add_edge(base(r,d)+e, base(r,e)+d)
    # This edge lifts from column i to column i+1, in the indicated order.
    G.add_edge(base(r,1)+1, base(r,0))
G.add_edge(base(0,2)+2, base(1,2)+2)
assert (set(G) == set(colour) and len(G) == 366 and nx.is_connected(G)
        and all(t == 3 for _,t in G.degree()) and nx.number_of_selfloops(G) == 0)

# A shortest path with distinct ends in a lift projects to a nonbacktracking
# walk, not necessarily a path. Include walks returning to the starting
# vertex: those ends could be different vertices in the lift.
nwalk = Counter()
same = Counter()
for start in G:
    frontier = [(None, start)]
    for length in range(1, 5):
        frontier = [(v,w) for prev,v in frontier for w in G[v] if w != prev]
        nwalk[length] += len(frontier)
        same[length, colour[start]] += sum(colour[w] == colour[start]
                                           for _,w in frontier)

print("cell vertex counts A,B,C,D:", tuple(Counter(colour.values())[c] for c in range(4)))
print("length | directed nonbacktracking walks | equal-colour endpoints A,B,C,D")
for length in range(1, 5):
    print(length, nwalk[length], tuple(same[length,c] for c in range(4)))
    assert nwalk[length] == 366 * 3 * 2**(length-1)
radii = (1, 1, 2, 3)
assert all(same[length,c] == 0 for c in range(4)
           for length in range(1, radii[c]+1))
print("All forbidden walk counts are zero, including walks with coincident projected ends.")
```
