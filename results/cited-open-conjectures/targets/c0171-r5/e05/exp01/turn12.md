```python
from math import isqrt
from collections import Counter
import networkx as nx

# Optimize the absolute order cutoff before applying the final index test.
packed = Counter()
maxima = {}
best = None
for L in range(2, 45):
    for N in range(max(3, L), 8*L):
        B = 5*N - 2*L
        A = (N-L)**2 * B
        for D in range(3, N+1):
            H = D*L**3
            threshold = A + H + 1 + isqrt(4*A*H)
            for u in (1, 2, 3):
                for s in (0, 1):
                    q = min(2*L, N-D+2+u+s)
                    if 4*q*D*B < threshold:
                        continue
                    packed[u,s] += 1
                    box = (N,D,L,u,s,q)
                    for name,val in (("N",N),("Delta",D),("layers",L)):
                        if name not in maxima or val > maxima[name][0]:
                            maxima[name] = (val,box)
                    x = 72*D*N + 28*u*(D+3)
                    y = 21*(D+3)*(q-s)
                    if x*x < D*y*y:
                        raise AssertionError(("surviving box",box))
print("packing-only maxima (value and attaining scalar tuple N,D,L,u,s,q):",maxima)
print("packing-only count:",sum(packed.values()),"after index test:",0)

# Check the graph-to-box geometry independently of the scalar enumeration.
# Use every peripheral BFS root, and the WORST representative in each layer.
stats = Counter()
for g in nx.graph_atlas_g():
    if len(g)<3 or not nx.is_connected(g) or g.number_of_edges()<len(g):
        continue
    K = nx.k_core(g,2)
    if list(nx.bridges(K)):
        continue
    off = set(g)-set(K)
    if any(g.degree(v)-K.degree(v)>1 for v in K) or any(g.degree(v)>2 for v in off):
        continue
    s = sum(g.degree(v)==2 for v in off)
    if s>1:
        continue
    N,D = len(K),max(dict(g.degree()).values())
    t = sum(g.degree(v)==1 for v in off)
    u = min(3,t)
    L = nx.diameter(K)+1
    r = nx.radius(g)
    q = min(2*L,N-D+2+u+s)
    assert 2*r<=q and D<=N
    stats["normalized graphs"] += 1
    for root in nx.periphery(K):
        levels = nx.single_source_shortest_path_length(K,root)
        maxima_by_layer = [0]*L
        for v,i in levels.items():
            maxima_by_layer[i] = max(maxima_by_layer[i],max(g.degree(w) for w in g[v]))
        assert sum(maxima_by_layer)<=5*N-2*L
        stats["peripheral BFS roots"] += 1
print("independent geometric audit through order seven:",dict(stats))
```
