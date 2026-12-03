```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt
import networkx as nx

# Close two ports a,b of B by a fresh L-edge thread. Let P be a shortest
# a-b path of length d and h the maximum distance in B to P. The cycle
# P + thread is a retract: map w in B to position min(d,dist_B(a,w)) on P.
# Its radius is therefore a lower bound. The midpoint of P gives the
# matching upper bound if L >= 2h + (d mod 2).
S = 10**24
@lru_cache(None)
def unit_lower(p):
    return isqrt(S*S//p)

def measure(B, a, b, L):
    n = len(B)
    adj = [list(B[u]) for u in range(n)] + [[] for _ in range(L-1)]
    tail = [a, *range(n,n+L-1), b]
    for u,v in zip(tail,tail[1:]):
        adj[u].append(v)
        adj[v].append(u)
    best = len(adj)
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
        best = min(best,ds[u])
    weights = Counter(len(adj[u])*len(adj[v])
                      for u,N in enumerate(adj) for v in N if u<v)
    return best, weights

stats = Counter()
sharp = {}
def test_block(B, pairs, label):
    n = len(B)
    D = dict(nx.all_pairs_shortest_path_length(B))
    for a,b in pairs:
        d = D[a][b]
        h = min(max(min(D[w][v] for v in P) for w in B)
                for P in nx.all_shortest_paths(B,a,b))
        threshold = 2*h + d%2
        first = 3 if a==b else 2
        for L in range(first,max(first,threshold)+4):
            r,W = measure(B,a,b,L)
            cr = (L+d)//2
            assert r>=cr
            stats[label,"closures"] += 1
            if L>=threshold:
                assert r==cr
                stats[label,"at/above threshold"] += 1
            if r>cr:
                stats[label,"positive radius drift below threshold"] += 1
                if L==threshold-1:
                    stats[label,"sharp by one"] += 1
                    key = (label,d%2)
                    if key not in sharp or sharp[key][0]<h:
                        sharp[key] = (h,n,a,b,d,L,r,cr,sorted(B.edges()))
            # Direct radical lower bounds, independent of the radius test.
            Rlo = sum(m*unit_lower(p) for p,m in W.items())
            assert Rlo > (r-1)*S
            # Verify R >= (L+d)/2 even below the radius threshold.
            # Equality can occur, so handle the exact regular cycle separately.
            if 2*Rlo < (L+d)*S:
                assert set(W)=={4} and W[4]==L+d
            stats[label,"positive margin"] += 1

for B in nx.graph_atlas_g():
    if len(B) and nx.is_connected(B):
        test_block(B,combinations_with_replacement(range(len(B)),2),"atlas")

# High-degree bounded blocks with two tails: both parities of d and a
# cut-locus obstruction designed to persist until the last short length.
for degree in (10,16):
    for gap in (1,2):
        N = gap*(degree-1)+1
        for parity in (0,1):
            for depth in (3,7):
                B = nx.path_graph(N)
                B.add_edges_from((N,i*gap) for i in range(degree))
                a,b = (0,N) if parity else (0,N-1)
                for v in (a,b):
                    start = len(B)
                    nx.add_path(B,[v,*range(start,start+depth)])
                test_block(B,[(a,b)],"fan with tails")

for label in ("atlas","fan with tails"):
    print(label, {k:v for (s,k),v in stats.items() if s==label})
    for parity in (0,1):
        if (label,parity) in sharp:
            h,n,a,b,d,L,r,cr,E = sharp[label,parity]
            print("sharp example (n,a,b,d,h,L,r,cycle radius):",(n,a,b,d,h,L,r,cr),
                  "edges:" if label=="atlas" else "hub degree:",
                  E if label=="atlas" else max(Counter(v for uv in E for v in uv).values()))
```
