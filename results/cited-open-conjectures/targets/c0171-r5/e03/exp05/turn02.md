```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx

# Two independent witnesses, allowing repeated neighborhoods, overlap,
# and a redundant witness that covers no old center. No R-gap cutoff.
Q = 10**24
@lru_cache(None)
def inv(p):
    t = isqrt(Q*Q // p)
    return t, t + (p*t*t != Q*Q)

def weights(g):
    d = list(map(len, g))
    return Counter(d[u]*d[v] for u,row in enumerate(g) for v in row if u < v)

def bounds(h):
    return tuple(sum(m*inv(p)[i] for p,m in h.items()) for i in (0,1))

def bfs(g, s):
    d = [-1]*len(g)
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in g[u]:
            if d[v] == -1:
                d[v] = d[u]+1
                q.append(v)
    return d

def cliques(xs, ds, prefix=()):
    for i,v in enumerate(xs):
        B = prefix+(v,)
        yield B
        yield from cliques([w for w in xs[i+1:] if ds[v][w] <= 2], ds, B)

def extend(g,B,C):
    n = len(g)
    h = [row.copy() for row in g]+[list(B),list(C)]
    for v in B:
        h[v].append(n)
    for v in C:
        h[v].append(n+1)
    return h

cnt = Counter()
best = {}
def rec(key,score,data):
    if key not in best or score[1] < best[key][0][1]:
        best[key] = score,data

def test(g, idx, tag):
    cnt["cores"] += 1
    n = len(g)
    ds = [bfs(g,v) for v in range(n)]
    ecc = list(map(max,ds))
    r = min(ecc)
    centers = [v for v in range(n) if ecc[v] == r]
    full = (1<<len(centers))-1
    groups = defaultdict(list)
    for B in cliques(list(range(n)),ds):
        mask = sum(1<<j for j,c in enumerate(centers)
                   if all(ds[c][v] == r for v in B))
        groups[mask].append(B)
    old = weights(g)
    l0,h0 = bounds(old)
    for m,bs in groups.items():
        for k,cs in groups.items():
            if k < m or (m|k) != full:
                continue
            for i,B in enumerate(bs):
                for C in (cs[i:] if k == m else cs):
                    if max(len(B),len(C)) < 2:
                        continue
                    cnt["covered"] += 1
                    h = extend(g,B,C)
                    ee = (max(bfs(h,n)),max(bfs(h,n+1)))
                    if min(ee) <= r:
                        cnt["new vertex prevented rise"] += 1
                        continue
                    # Old distances are unchanged by either or both witnesses.
                    rad = r+1
                    rank = sum(map(len,h))//2 - len(h)+1
                    redundant = full in (m,k)
                    cnt["raised"] += 1
                    cnt["raised, redundant cover"] += redundant
                    cnt["raised, both shared"] += min(len(B),len(C)) >= 2
                    cnt["raised, rank>=5"] += rank >= 5
                    f = weights(h)
                    lo,hi = bounds(f)
                    gap = lo-rad*Q,hi-rad*Q
                    cost = lo-h0,hi-l0
                    cnt["positive gap"] += gap[0] > 0
                    cnt["negative total cost"] += cost[1] < 0
                    data = (idx,tag,B,C,centers,r,ee,rank,sorted(f.items()))
                    rec("gap",gap,data)
                    if rank >= 5:
                        rec("gap rank>=5",gap,data)
                        rec("cost rank>=5",cost,data)
                        if not redundant and min(len(B),len(C)) >= 2:
                            rec("gap rank>=5, both shared and both necessary",gap,data)
                        if redundant:
                            rec("gap rank>=5, redundant cover",gap,data)
                    if gap[0] <= 0:
                        print("SIGN CHECK",gap,data,"base",sorted(nx.graph_atlas(idx).edges()),flush=True)
                        if gap[1] < 0:
                            assert min(max(bfs(h,v)) for v in range(n+2)) == rad
                            raise SystemExit

def addpath(g,a,L,b=None):
    k = len(g)
    t = L if b is None else L-1
    g.extend([] for _ in range(t))
    walk = [a]+list(range(k,k+t))+([] if b is None else [b])
    for u,v in zip(walk,walk[1:]):
        g[u].append(v)
        g[v].append(u)

for idx,A in enumerate(nx.graph_atlas_g()):
    n = len(A)
    if not (2 <= n <= 6) or not nx.is_connected(A):
        continue
    base = [list(A[u]) for u in range(n)]
    for a in range(n):
        for L in (5,6):
            g = [row.copy() for row in base]
            addpath(g,a,L)
            test(g,idx,("tail",a,L))
    for a,b in combinations(range(n),2):
        for L in (6,7):
            g = [row.copy() for row in base]
            addpath(g,a,L,b)
            test(g,idx,("ear",a,b,L))
        for s,t in ((2,3),(3,2),(3,3)):
            g = [row.copy() for row in base]
            addpath(g,a,s)
            addpath(g,b,t)
            test(g,idx,("two tails",a,s,b,t))

print("Counts, before isomorphism reduction:",dict(cnt))
print("Integer interval endpoints are divided by",Q)
print("Data: atlas index, extension, B, C, old centers, old radius, new eccentricities, final rank, final degree-product histogram")
for key,(score,data) in best.items():
    print(key,score,data,"base",sorted(nx.graph_atlas(data[0]).edges()))
```
