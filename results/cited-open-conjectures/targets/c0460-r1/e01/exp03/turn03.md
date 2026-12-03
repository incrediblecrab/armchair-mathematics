```python
from collections import Counter, deque
import sympy as sp

def skeleton(shape, k):
    edges, ports, n = [], [], 0
    for h in (10, 13, 16):
        sites = list(range(n, n+h))
        hub, tip = n+h, n+h+1
        n += h+2
        edges.extend((hub, v, 1) for v in sites)
        edges.extend((u, v, 2) for u, v in zip(sites, sites[1:]))
        edges.append((hub, tip, 19))
        ports.append((sites[0], sites[-1]))
    edges.extend([(ports[0][1], ports[1][0], k+1),
                  (ports[1][1], ports[2][0], 2*k)])
    if shape == "path":
        edges.extend([(n, ports[0][0], 4*k-1), (ports[2][1], n+1, k+2)])
        n += 2
    else:
        edges.append((ports[2][1], ports[0][0], 4*k-1))
        if shape == "branched":
            edges.append((ports[2][1], ports[0][0], 4*k+1))
    return n, edges

# An integer decision test, independent of the expanded order.
# On thread e=(u,v,L) at offset t, the largest distance on a DIFFERENT
# thread f=(a,b,F) is min(t+A, C, L-t+B), from the two endpoint distances.
# Thus f excludes just one interval of center positions at trial radius r.
def compressed_radius(n, edges):
    inf = 1 + sum(L for u,v,L in edges)
    d = [[inf]*n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for u,v,L in edges:
        d[u][v] = d[v][u] = min(d[u][v], L)
    for row in d:
        for i in range(n):
            di, base = d[i], d[i][d.index(row)] if False else None
        # The indexed Floyd-Warshall loop below also handles parallel threads.
    for j in range(n):
        dj = d[j]
        for di in d:
            base = di[j]
            for z in range(n):
                di[z] = min(di[z], base+dj[z])
    tables = []
    for i,(u,v,L) in enumerate(edges):
        caps = []
        for j,(a,b,F) in enumerate(edges):
            if i != j:
                A = (d[u][a]+d[u][b]+F)//2
                B = (d[v][a]+d[v][b]+F)//2
                C = (L+F+min(d[u][a]+d[v][b], d[v][a]+d[u][b]))//2
                caps.append((A,B,C))
        tables.append((L,(L+d[u][v])//2,caps))
    def center(r):
        for i,(L,owncap,caps) in enumerate(tables):
            # The two pieces of the center's own thread contribute
            # min(t,owncap) and min(L-t,owncap).
            left,right = (max(0,L-r),min(L,r)) if owncap>r else (0,L)
            if left>right:
                continue
            forbidden = []
            for A,B,C in caps:
                if C>r:
                    lo,hi = max(left,r-A+1),min(right,L+B-r-1)
                    if lo<=hi:
                        forbidden.append((lo,hi))
            t = left
            for lo,hi in sorted(forbidden):
                if lo>t:
                    break
                t = max(t,hi+1)
            if t<=right:
                return i,t
        return None
    lo,hi = -1,inf
    while hi-lo>1:
        mid = (lo+hi)//2
        if center(mid) is None:
            lo = mid
        else:
            hi = mid
    return hi,center(hi)

def edge_counts(n, edges):
    deg = [0]*n
    for u,v,L in edges:
        deg[u] += 1
        deg[v] += 1
    C = Counter()
    for u,v,L in edges:
        if L == 1:
            C[deg[u]*deg[v]] += 1
        else:
            C[2*deg[u]] += 1
            C[2*deg[v]] += 1
            C[4] += L-2
    return C

def direct(n, edges):
    adj = [[] for _ in range(n)]
    for u,v,L in edges:
        for _ in range(L-1):
            w = len(adj)
            adj.append([u])
            adj[u].append(w)
            u = w
        adj[u].append(v)
        adj[v].append(u)
    r = len(adj)
    for s in range(len(adj)):
        ds = [-1]*len(adj)
        ds[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if ds[v]<0:
                    ds[v] = ds[u]+1
                    q.append(v)
        r = min(r,ds[u])
    return r,Counter(len(adj[u])*len(adj[v])
                     for u in range(len(adj)) for v in adj[u] if u<v)

for shape,A,slope2 in (("path",8,8),("circle",7,7),("branched",11,7)):
    offsets = []
    for k in (1,2,3,7,15,32,10**30,10**30+1):
        n,E = skeleton(shape,k)
        r,witness = compressed_radius(n,E)
        C = edge_counts(n,E)
        if k<=32:
            r0,C0 = direct(n,E)
            assert r0==r and C0==C
        C[4] -= A*k
        Roff = sum(m/sp.sqrt(p) for p,m in C.items())
        offsets.append(Roff)
        if k>=10**30:
            print(shape, "k =", k, "2r -", slope2, "* k =", 2*r-slope2*k,
                  "center (thread,offset) =", witness)
    assert all(x==offsets[0] for x in offsets)
    print(shape, "exact R -", A, "*k/2 =", offsets[0])
```
