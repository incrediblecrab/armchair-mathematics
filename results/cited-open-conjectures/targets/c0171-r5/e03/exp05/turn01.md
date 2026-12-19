```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx

# One shared witness on a short block with either a long ear or a long tail.
# Enumerate all support sets that could displace every old center, not just
# maximal cliques or minimum-cardinality supports.
Q = 10**24

@lru_cache(None)
def term(p):
    t = isqrt(Q*Q // p)
    return t, t + (p*t*t != Q*Q)

def weights(adj):
    d = list(map(len, adj))
    return Counter(d[u]*d[v] for u, row in enumerate(adj) for v in row if u < v)

def bounds(h):
    return tuple(sum(m*term(p)[i] for p,m in h.items()) for i in (0,1))

def bfs(adj, s):
    ds = [-1]*len(adj)
    ds[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if ds[v] < 0:
                ds[v] = ds[u]+1
                q.append(v)
    return ds

def cliques(xs, ds, prefix=()):
    for i, v in enumerate(xs):
        B = prefix+(v,)
        if len(B) >= 2:
            yield B
        yield from cliques([w for w in xs[i+1:] if ds[v][w] <= 2], ds, B)

counts = Counter()
best = {}
def record(key, lo, hi, data):
    if key not in best or hi < best[key][1]:
        best[key] = (lo, hi, data)

def test(base, adj, tag):
    counts["cores"] += 1
    ds = [bfs(adj,u) for u in range(len(adj))]
    ecc = list(map(max,ds))
    r = min(ecc)
    centers = [i for i,e in enumerate(ecc) if e == r]
    xs = [v for v in range(len(adj)) if all(ds[c][v] == r for c in centers)]
    if len(xs) < 2:
        return
    old = weights(adj)
    l0,h0 = bounds(old)
    for B in cliques(xs, ds):
        counts["center-covering"] += 1
        g = [row.copy() for row in adj] + [list(B)]
        for v in B:
            g[v].append(len(adj))
        enew = max(bfs(g,len(adj)))
        # Every old center now has eccentricity r+1. Other old vertices
        # retain distances to old vertices, since each B has diameter <=2.
        if enew <= r:
            counts["new center prevents rise"] += 1
            continue
        rad = r+1
        rank = sum(map(len,g))//2 - len(g)+1
        counts["raised"] += 1
        counts["raised, rank>=5"] += rank >= 5
        h = weights(g)
        lo,hi = bounds(h)
        gap = lo-rad*Q, hi-rad*Q
        cost = lo-h0, hi-l0
        data = (base,tag,B,centers,r,enew,rank,sorted(old.items()),sorted(h.items()))
        record("gap",*gap,data)
        if rank >= 5:
            record("gap rank>=5",*gap,data)
            record("cost rank>=5",*cost,data)
        if len(B) >= 5:
            record("gap |B|>=5",*gap,data)
        counts["certified positive gap"] += gap[0] > 0
        counts["certified negative cost"] += cost[1] < 0
        if gap[0] <= 0:
            print("SIGN CHECK",gap,data,flush=True)
            if gap[1] < 0:
                assert min(max(bfs(g,v)) for v in range(len(g))) == rad
                raise SystemExit

for idx,A in enumerate(nx.graph_atlas_g()):
    k = len(A)
    if not (2 <= k <= 7) or not nx.is_connected(A):
        continue
    a0 = [list(A[u]) for u in range(k)]
    for a in range(k):
        for L in (5,6):
            adj = [row.copy() for row in a0]+[[] for _ in range(L)]
            walk = [a]+list(range(k,k+L))
            for u,v in zip(walk,walk[1:]):
                adj[u].append(v); adj[v].append(u)
            test(idx,adj,("tail",a,L))
    for a,b in combinations(range(k),2):
        for L in (6,7,10,11):
            adj = [row.copy() for row in a0]+[[] for _ in range(L-1)]
            walk = [a]+list(range(k,k+L-1))+[b]
            for u,v in zip(walk,walk[1:]):
                adj[u].append(v); adj[v].append(u)
            test(idx,adj,("ear",a,b,L))
print("Counts (labeled terminal choices; no isomorphism claim):",dict(counts))
print("Score endpoints are integers divided by",Q)
print("Data: atlas index, extension, B, old centers, old radius, new vertex eccentricity, final cycle rank, old/new degree-product histograms")
for key,val in best.items():
    print(key,val,"block edges",sorted(nx.graph_atlas(val[2][0]).edges()))
```
