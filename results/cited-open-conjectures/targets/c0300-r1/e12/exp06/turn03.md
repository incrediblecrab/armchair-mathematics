```python
from itertools import permutations, product, combinations
from functools import cache
from collections import Counter
import networkx as nx

C = nx.cycle_graph(5)
for path in [(4,5,6,0),(6,7,8,1),(8,9,10,2),(11,12,13,14,15,11)]:
    nx.add_path(C,path)
C.add_edges_from(zip(range(11,16),(3,5,7,9,10)))
R = nx.Graph()
for k in (1,7):
    a,b,u,v,c,d = range(k,k+6)
    R.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,v)])
L = nx.cycle_graph(5)
L.add_edges_from([(0,5),(1,6)])
G = [C.subgraph(set(C)-{11}), C.subgraph(set(C)-{0}), R, L]
P = [(3,12,15),(1,4,6),(0,3,9),(5,6,3)]
templates = [
    [18,9,20,3,12,18,12,17,6,24,3,5,10,5,24],
    [12,3,24,3,12,17,6,17,10,20,5,18,9,20,10],
    [10,10,3,20,20,5,24,3,10,20,20,24,5],
    [24,5,18,9,6,3,10],
]
local = [dict(zip(sorted(g),row,strict=True)) for g,row in zip(G,templates)]
for g,row in zip(G,local):
    assert all(0<a<32 and a.bit_count()==2 for a in row.values())
    assert all(not(row[u]&row[v]) for u,v in g.edges)

H = [tuple(sum(1<<p[j] for j in range(5) if a>>j&1) for a in range(32))
     for p in permutations(range(5))]
perms = tuple(permutations(range(3)))
neighbors = [[j for j in range(4) if j!=i] for i in range(4)]
edges = tuple(combinations(range(4),2))
def port_domain(i,perm):
    native = [local[i][P[i][j]] for j in perm]
    return tuple(sorted({tuple(h[a] for a in native) for h in H}))
D = [[port_domain(i,p) for p in perms] for i in range(4)]
print("Native port triples:", [tuple(row[v] for v in ports) for row,ports in zip(local,P)])
print("Distinct permuted domains:",[len(set(d)) for d in D])

@cache
def compatible(d0,d1,d2,d3):
    a = d0[0]  # Simultaneous global color renaming costs no solutions.
    for b in d1:
        if a[0]&b[0]: continue
        for c in d2:
            if a[1]&c[0] or b[1]&c[1]: continue
            for d in d3:
                if not(a[2]&d[0] or b[2]&d[1] or c[2]&d[2]):
                    return a,b,c,d

outcomes = Counter()
for idx in product(range(6),repeat=4):
    ts = compatible(*(D[i][k] for i,k in enumerate(idx)))
    outcomes[bool(ts)] += 1
    if ts is None: continue
    gl = []
    for i,k in enumerate(idx):
        h = next(h for h in H if tuple(h[local[i][P[i][j]]] for j in perms[k])==ts[i])
        gl.append({v:h[m] for v,m in local[i].items()})
    for i,g in enumerate(G):
        assert all(m.bit_count()==2 for m in gl[i].values())
        assert all(not(gl[i][u]&gl[i][v]) for u,v in g.edges)
    for i,j in edges:
        u = P[i][perms[idx[i]][neighbors[i].index(j)]]
        v = P[j][perms[idx[j]][neighbors[j].index(i)]]
        assert not(gl[i][u]&gl[j][v])
print("Assignments certified with just the four fixed local templates:",dict(outcomes))
print("Distinct seam problems tested:",compatible.cache_info().currsize)
```
