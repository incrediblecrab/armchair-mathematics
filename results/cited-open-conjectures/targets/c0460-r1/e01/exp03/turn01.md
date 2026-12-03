```python
from collections import Counter, deque
from itertools import product
from math import isqrt
import sympy as sp

# Three fixed short components. In each, a hub sees every site of a
# subdivided path; the first and last sites are its two ports.
def build(shape, gap, depth, k):
    adj = []
    def vertex():
        adj.append([])
        return len(adj) - 1
    def edge(u, v):
        assert u != v and v not in adj[u]
        adj[u].append(v)
        adj[v].append(u)
    def thread(u, v, length):
        for _ in range(length - 1):
            w = vertex()
            edge(u, w)
            u = w
        edge(u, v)

    ports = []
    for h in (10, 13, 16):
        sites = [vertex() for _ in range(h)]
        hub = vertex()
        for v in sites:
            edge(hub, v)
        for u, v in zip(sites, sites[1:]):
            thread(u, v, gap)
        if depth:
            thread(hub, vertex(), depth)
        ports.append((sites[0], sites[-1]))

    a, b, c = k + 1, 2*k, 4*k - 1
    thread(ports[0][1], ports[1][0], a)
    thread(ports[1][1], ports[2][0], b)
    if shape == "path":
        thread(vertex(), ports[0][0], c)
        thread(ports[2][1], vertex(), k + 2)
    else:
        thread(ports[2][1], ports[0][0], c)
        if shape == "branched":
            thread(ports[2][1], ports[0][0], 4*k + 1)
    return adj, a + b + c + 6  # shortest ring through all three components

def measure(adj):
    n = len(adj)
    r, diam = n, 0
    for s in range(n):
        d = [-1]*n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        ecc = d[u]  # last vertex removed by BFS is farthest
        r = min(r, ecc)
        diam = max(diam, ecc)
    counts = Counter(len(adj[u])*len(adj[v])
                     for u in range(n) for v in adj[u] if u < v)
    return r, diam, counts

# Integer enclosure of the exact margin sum_p sig[p]/sqrt(p).
S = 10**30
def bounds(sig):
    lo = hi = 0
    for p, m in sig:
        a = isqrt(S*S // p)
        b = a + (a*a*p != S*S)
        lo += min(m*a, m*b)
        hi += max(m*a, m*b)
    return lo, hi

ks = (1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64)
for shape in ("circle", "path", "branched"):
    rows = []
    for gap, depth, k in product((1, 2), (0, 7, 19), ks):
        adj, P = build(shape, gap, depth, k)
        r, D, counts = measure(adj)
        counts[4] -= 2*(r-1)
        sig = tuple(sorted((p, m) for p, m in counts.items() if m))
        lo, hi = bounds(sig)
        rows.append((lo, hi, sig, gap, depth, k, len(adj), r, D, P))
    best = min(rows, key=lambda row: row[0])
    lo, hi, sig, gap, depth, k, n, r, D, P = best
    assert all(t[2] == sig or t[0] > hi for t in rows)
    expr = sum(m/sp.sqrt(p) for p, m in sig)
    print(shape, "tested", len(rows), "certified positive", sum(t[0] > 0 for t in rows))
    print("minimum margin:", expr, "at (gap,depth,k,n,r,D) =", (gap,depth,k,n,r,D))
    print("gap=2, depth=19: (k,r,2r-D,r-floor(P/2))" if shape != "path"
          else "gap=2, depth=19: (k,r,2r-D)")
    print([(t[5], t[7], 2*t[7]-t[8]) + ((t[7]-t[9]//2,) if shape != "path" else ())
           for t in rows if t[3:5] == (2,19)])
```
