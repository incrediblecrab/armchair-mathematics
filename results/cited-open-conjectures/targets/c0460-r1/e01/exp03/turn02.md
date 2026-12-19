```python
from collections import Counter, deque
from math import isqrt
import networkx as nx
import sympy as sp

def expand(n, edges, lengths):
    adj = [[] for _ in range(n)]
    for (u, v), L in zip(edges, lengths, strict=True):
        for _ in range(L - 1):
            w = len(adj)
            adj.append([u])
            adj[u].append(w)
            u = w
        assert u != v and v not in adj[u]
        adj[u].append(v)
        adj[v].append(u)
    return adj

def radius(adj):
    n = len(adj)
    best = n
    for s in range(n):
        d = [-1]*n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u]+1
                    q.append(v)
        best = min(best, d[u])
    return best

def weights(adj):
    return Counter(len(N)*len(adj[v])
                   for u, N in enumerate(adj) for v in N if u < v)

def exact(counts):
    return sum(m/sp.sqrt(p) for p,m in counts.items())

# Check the radius step used for parity compression. If subdividing any
# edge twice raises rad by at most one, a thread of length >=4 can be
# shortened by two without increasing the margin (R drops exactly one).
steps = Counter()
for G in nx.graph_atlas_g():
    n = len(G)
    if not (2 <= n <= 6) or not nx.is_connected(G):
        continue
    E = list(G.edges())
    lengths = [1]*len(E)
    r = radius(expand(n, E, lengths))
    for j in range(len(E)):
        lengths[j] = 3
        dr = radius(expand(n, E, lengths)) - r
        assert dr in (0,1)
        steps[dr] += 1
        lengths[j] = 1
print("radius change on double subdivision, all marked atlas edges n<=6:", sorted(steps.items()))

# Apply compression to EVERY edge independently, including hub spokes.
# Lower-envelope certificate: R is smallest at minimum lengths; radius
# is largest at length three among the compressed representatives.
def skeleton(shape, mask):
    E, ports, n = [], [], 0
    for i, h in enumerate((10,13,16)):
        hub = n+h
        E.extend((hub,v) for v in range(n,hub))
        E.extend((v,v+1) for v in range(n,hub-1))
        ports.append((n,hub-1))
        n = hub+1
        if mask >> i & 1:
            E.append((hub,n))
            n += 1
    E += [(ports[0][1],ports[1][0]), (ports[1][1],ports[2][0])]
    if shape == "path":
        E += [(n,ports[0][0]), (ports[2][1],n+1)]
        n += 2
    else:
        E.append((ports[2][1],ports[0][0]))
        if shape == "branched":
            E.append(E[-1])
    L = [1]*len(E)
    if shape == "branched":
        L[-1] = 2  # name the longer of the parallel threads last
    return n,E,L

S = 10**30
for shape in ("circle","path","branched"):
    print(shape, "mask: (minimum-length R, all-three radius, certified floor of lower margin)")
    records = []
    for mask in range(8):
        n,E,L = skeleton(shape,mask)
        small = expand(n,E,L)
        large = expand(n,E,[3]*len(E))
        C = weights(small)
        r3 = radius(large)
        low = sum(m*isqrt(S*S//p) for p,m in C.items()) - (r3-1)*S
        high = low + sum(C.values())
        assert low//S == high//S
        print(mask, (str(exact(C)),r3,low//S))
        records.append((low,high,mask,exact(C)-r3+1))
    a,b,mask,margin = min(records)
    assert all(t[0] > b or t[3] == margin for t in records)
    print("worst envelope:", mask, margin, "strictly positive:", a>0)
```
