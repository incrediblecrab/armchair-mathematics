```python
from itertools import permutations, product
from collections import Counter
import networkx as nx

C = nx.Graph()
for path in [(0,1,2,3,4,0),(4,5,6,0),(6,7,8,1),(8,9,10,2),(11,12,13,14,15,11)]:
    nx.add_path(C, path)
C.add_edges_from(zip((3,5,7,9,10), range(11,16)))
R = nx.Graph()
for a in (0,6):
    b,u,v,c,d = range(a+1,a+6)
    for path in [(a,u,b),(a,v,b),(a,c,d,b),(12,u),(13,v)]:
        nx.add_path(R, path)
R.add_edge(12,13)

def rename(mask, p):
    return sum(1 << p[j] for j in range(5) if mask & (1 << j))

T = (3,12,20)
patches = []
for name,G,deleted,ports,values,palette in [
    ('C-0', C, 0, (1,4,6), (3,12,17,12,3,20,10,20,9,18,6,24,5,18,9), (0,1,2,3,4)),
    ('C-11', C, 11, (15,3,12), (10,17,12,3,20,10,20,9,6,24,3,5,18,5,24), (2,3,4,0,1)),
    ('R-x', R, 12, (13,2,8), (20,24,3,3,9,6,10,24,5,5,20,3,24), (2,3,4,0,1))
]:
    assert set(ports) == set(G[deleted])
    H = G.copy()
    H.remove_node(deleted)
    law = dict(zip(sorted(H), (rename(m,palette) for m in values), strict=True))
    assert tuple(law[v] for v in ports) == T
    assert all(m.bit_count() == 2 for m in law.values())
    assert all(not law[u] & law[v] for u,v in H.edges)
    patches.append((name,H,ports,law))
    print(name, "normalized ports", ports, "normalized vertex masks", tuple(law.values()))

palettes = list(permutations(range(5)))
lookup = {}
for p in permutations(range(3)):
    counts = Counter()
    for r in palettes:
        right = tuple(rename(T[j],r) for j in p)
        overlap = sum(1 << i for i in range(3) if T[i] & right[i])
        counts[overlap] += 1
        lookup.setdefault((p,overlap),r)
    print("port matching", p, "palette counts in overlap-mask order 0..7",
          tuple(counts[i] for i in range(8)))

for i,j in [(0,1),(0,2),(1,2)]:
    X,H,px,lx = patches[i]
    Y,K,py,ly = patches[j]
    misses,passed = [],0
    for p in permutations(range(3)):
        for lengths in product((1,2),repeat=3):
            overlap = sum(1 << k for k,d in enumerate(lengths) if d == 2)
            r = lookup.get((p,overlap))
            if r is None:
                misses.append((p,lengths))
                continue
            G = nx.compose(nx.relabel_nodes(H,lambda v:(0,v)),
                           nx.relabel_nodes(K,lambda v:(1,v)))
            law = {(0,v):m for v,m in lx.items()} | {(1,v):rename(m,r) for v,m in ly.items()}
            for k,d in enumerate(lengths):
                a,b = (0,px[k]),(1,py[p[k]])
                if d == 1:
                    G.add_edge(a,b)
                else:
                    z = (2,k)
                    free = 31 & ~(law[a] | law[b])
                    assert free.bit_count() >= 2
                    low = free & -free
                    law[z] = low | ((free-low) & -(free-low))
                    nx.add_path(G,(a,z,b))
            assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) <= 3
            assert not any(nx.triangles(G).values())
            assert set(law) == set(G) and all(m.bit_count()==2 for m in law.values())
            assert all(not law[a] & law[b] for a,b in G.edges)
            pentagon = (11,12,13,14,15) if X == 'C-0' else (0,1,2,3,4)
            assert all(G.has_edge((0,v),(0,pentagon[(k+1)%5])) for k,v in enumerate(pentagon))
            passed += 1
    print(X,Y,"exact chi_f=5/2 certificates",passed,"of 48; fixed-law misses:",misses)

# Swapping the two nondistinguished ports is the palette swap 3 <-> 4.
# Thus there are only two matching types. Print one witness per parity mask.
for p in ((0,1,2),(1,0,2)):
    print("representative", p, "right palette permutations for masks 0..7:",
          [lookup.get((p,m)) for m in range(8)])
```
