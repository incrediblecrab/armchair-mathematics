```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import isqrt

Q = 10**12

@lru_cache(None)
def unit(p):
    a = isqrt(Q*Q // p)
    return a, a + (a*a*p != Q*Q)

def interval(h):
    return tuple(sum(c*unit(p)[i] for p,c in h.items()) for i in (0,1))

def products(adj):
    d = list(map(len, adj))
    return Counter(d[u]*d[v] for u,row in enumerate(adj) for v in row if u < v)

def bfs(adj, s):
    d = [-1]*len(adj)
    d[s] = 0
    q = [s]
    for u in q:
        t = d[u]+1
        for v in adj[u]:
            if d[v] < 0:
                d[v] = t
                q.append(v)
    return d

def patterns(n,k):
    pool = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
    seen = set()
    for ch in combinations(pool,k):
        if ch in seen:
            continue
        for t in range(n):
            for e in (-1,1):
                seen.add(tuple(sorted(tuple(sorted(((t+e*i)%n,(t+e*j)%n))) for i,j in ch)))
        yield ch

def check(adj, desc):
    ds = [bfs(adj,u) for u in range(len(adj))]
    assert all(-1 not in d for d in ds)
    ecc = Counter(max(d) for d in ds)
    r = min(ecc)
    h = products(adj)
    lo,hi = interval(h)
    if lo < r*Q:
        import sympy as sp
        gap = sum(c/sp.sqrt(p) for p,c in h.items())-r
        if gap.is_negative is None:
            raise ArithmeticError((desc,h,r,gap))
        if gap.is_negative:
            print("HIT",desc,"products",sorted(h.items()),"ecc",sorted(ecc.items()),"gap",gap)
            raise SystemExit
    return r, sorted(ecc.items()), sorted(h.items()), (lo-r*Q, hi-r*Q)

stats = Counter()
best = {}
spread = {}
for k,ns in [(2,range(5,15)),(3,range(5,11))]:
    for n in ns:
        for ch in patterns(n,k):
            stats["base patterns"] += 1
            base = [(i,i+1) for i in range(n-1)]+[(0,n-1)]+list(ch)
            for rung in range(-1,n):
                key = (k,rung >= 0)
                sign_r = []
                for bits in range(1 << (k+1)):
                    if bits == 0 and rung < 0:
                        stats["disconnected"] += 1
                        continue
                    adj = [[] for _ in range(2*n)]
                    def edge(i,j):
                        adj[i].append(j)
                        adj[j].append(i)
                    for a,(u,v) in enumerate(base):
                        b = 0 if a<n-1 else (bits >> (a-n+1))&1
                        edge(2*u,2*v+b)
                        edge(2*u+1,2*v+1-b)
                    if rung >= 0:
                        edge(2*rung,2*rung+1)
                    if not sign_r:
                        h = products(adj)
                        lo,hi = interval(h)
                        delta = max(map(len,adj))
                        # Each distinct support costs at least 1/(2 sqrt(delta+1)).
                        leaf_lb = unit(4*(delta+1))[0]
                    ds = [bfs(adj,2*v) for v in range(n)]
                    assert all(-1 not in row for row in ds)
                    ecc = list(map(max,ds))
                    r = min(ecc)
                    desc = (n,ch,rung,bits)
                    sign_r.append((r,bits))
                    stats["connected"] += 1
                    g = lo-r*Q
                    if key not in best or g < best[key][0]:
                        best[key] = (g,desc,check(adj,desc))
                    if g < 0:
                        check(adj,desc)
                    if g >= Q:
                        stats["leaf-safe by bare R >= r+1"] += 1
                        continue
                    cap = min(2*n,(Q-1-g)//leaf_lb)
                    if cap == 0:
                        stats["leaf-safe by one-leaf cost"] += 1
                        continue
                    stats["requiring center-cover screen"] += 1
                    centers = [2*v+s for v in range(n) if ecc[v]==r for s in (0,1)]
                    full = (1<<len(centers))-1
                    cover = [sum(1<<i for i,c in enumerate(centers)
                                 if ds[c//2][u^(c&1)] == r) for u in range(2*n)]
                    active = [u for u,m in enumerate(cover) if m]
                    for size in range(1,min(cap,len(active))+1):
                        for supp in combinations(active,size):
                            mask = 0
                            for u in supp:
                                mask |= cover[u]
                            if mask != full:
                                continue
                            stats["budget-feasible covers reindexed"] += 1
                            aug = [row.copy() for row in adj]
                            for u in supp:
                                aug[u].append(len(aug))
                                aug.append([u])
                            cert = check(aug,(desc,supp))
                            assert cert[0] == r+1
                low,high = min(sign_r),max(sign_r)
                width = high[0]-low[0]
                if key not in spread or width > spread[key][0]:
                    spread[key] = (width,(n,ch,rung),low,high)
print("counts",dict(stats))
print("bits: path tree uncrossed; bit 0 closes cycle; subsequent bits follow listed chords.",
      "rung -1 means none. Vertex 2*v+s denotes sheet s. Bounds scaled by",Q)
for key in sorted(best):
    print("chord count, has rung:",key,"closest bare (lower bound, description, certificate):",best[key])
    print("largest fixed-index radius spread (width, base, (min radius,bits), (max radius,bits)):",spread[key])
```
