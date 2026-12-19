```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx
import sympy as sp

S = 10**12

@lru_cache(None)
def bounds(p):
    a = isqrt(S*S // p)
    return a, a + int(a*a*p != S*S)

def expr(C, k=1, r=0):
    return sum((sp.Integer(k*c)/sp.sqrt(p) for p,c in C), -sp.Integer(r))

def interval(C, k, r):
    return (sum(k*c*bounds(p)[0] for p,c in C)-S*r,
            sum(k*c*bounds(p)[1] for p,c in C)-S*r)

def compare(X, Y):
    A,k,r = X
    B,j,t = Y
    a,b = interval(A,k,r)
    c,d = interval(B,j,t)
    if a > d: return 1
    if b < c: return -1
    return int(sp.sign(sp.simplify(expr(A,k,r)-expr(B,j,t))))

zero = ((), 0, 0)

@lru_cache(None)
def words(k):
    out = []
    for z in range(1 << k):
        w = format(z, f"0{k}b")
        v = ''.join('1' if x == '0' else '0' for x in reversed(w))
        if all(w <= s[i:]+s[:i] for s in (w,v) for i in range(k)):
            out.append(w)
    return out

def ring_radius(B, a, b, w):
    k = len(w)
    inner = [v for v in B if v != a and v != b]
    N = k*(len(inner)+1)
    adj = [[] for _ in range(N)]
    for i,bit in enumerate(w):
        u,v = i,(i+1)%k
        if bit == '1': u,v = v,u
        ids = {a:u, b:v}
        ids.update((x,k+i*len(inner)+j) for j,x in enumerate(inner))
        for x,y in B.edges:
            s,t = ids[x],ids[y]
            adj[s].append(t)
            adj[t].append(s)
    ecc = []
    for s in range(N):
        dist = [-1]*N
        dist[s] = 0
        queue = [s]
        for x in queue:
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x]+1
                    queue.append(y)
        assert len(queue) == N
        ecc.append(max(dist))
    return min(ecc)

def experiment():
    totals, by_k = Counter(), Counter()
    best = None
    nonpositive = []
    for B in nx.graph_atlas_g():
        if len(B) < 3 or not nx.is_connected(B): continue
        dist = dict(nx.all_pairs_shortest_path_length(B))
        D = max(max(row.values()) for row in dist.values())
        aut = list(nx.isomorphism.GraphMatcher(B,B).isomorphisms_iter())
        seen = set()
        for a,b in combinations(sorted(B),2):
            if (a,b) in seen or B.degree(a) != B.degree(b): continue
            seen.update(tuple(sorted((f[a],f[b]))) for f in aut)
            if any(f[a] == b and f[b] == a for f in aut): continue
            totals["asymmetric_block_classes"] += 1
            q = dist[a][b]
            deg = dict(B.degree())
            deg[a] *= 2
            deg[b] *= 2
            C = tuple(sorted(Counter(deg[u]*deg[v] for u,v in B.edges).items()))
            if compare((C,2,q),zero) <= 0:
                nonpositive.append((list(B.edges),a,b,q,C))
                continue
            tested = False
            T = max(max(dist[a].values()),max(dist[b].values()))
            k = 4
            while compare((C,k,k*q//2+D),zero) < 0:
                tested = True
                totals["eligible_block_sizes"] += 1
                if compare((C,k,(k//2-1)*q+T),zero) >= 0:
                    totals["also_prunable_by_nearer_endpoint"] += 1
                radii = set()
                for w in words(k):
                    r = ring_radius(B,a,b,w)
                    radii.add(r)
                    by_k[k] += 1
                    X = (C,k,r)
                    if best is None or compare(X,best) < 0: best = X
                    if compare(X,zero) < 0:
                        print("HIT: edges, terminals, word, block product counts, radius, R:",
                              sorted(B.edges), (a,b), w, C, r, expr(C,k))
                        return
                totals["sizes_with_radius_change"] += int(len(radii)>1)
                k += 2
            totals["blocks_reaching_BFS"] += int(tested)
    print("Connected atlas blocks of orders 3..7; unordered terminal pairs modulo automorphisms.")
    print(dict(totals))
    print("Orientation representatives checked by all-vertex BFS:", sorted(by_k.items()))
    print("Blocks with 2W<=q:",len(nonpositive),nonpositive[:2])
    if best is not None:
        print("Exact least R-rad among BFS cases:",sp.simplify(expr(*best)))
    print("No strict hit in enumerated rings.")

experiment()
```
