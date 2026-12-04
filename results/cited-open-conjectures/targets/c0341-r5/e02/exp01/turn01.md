```python
from collections import deque
from fractions import Fraction
import networkx as nx

def build(k, t):
    N, A = (2*k + 1)*t + 2*k + 3, k*t + k + 1
    d = N - 2*A
    G, start = nx.Graph(), []

    # Vertex v receives the A consecutive residues starting at start[v] mod N.
    def vertex(s):
        v = len(start)
        G.add_node(v)
        start.append(s % N)
        return v

    def extend(v, length, step):
        for _ in range(length):
            w = vertex(start[v] + step)
            G.add_edge(v, w)
            v = w
        return v

    u = vertex(0)
    v = extend(u, 2, A + d)
    for i in range(t):
        assert (start[v] - start[u]) % N == d - i
        x = extend(u, 2*k - 1, A)
        a, b = vertex(start[x] + A), vertex(start[v] + A + d)
        G.add_edges_from([(x, a), (x, b), (v, a), (v, b)])
        u, v = a, b
    z = extend(u, 2*k, A)
    G.add_edge(z, v)
    assert (start[z] + A) % N == start[v]
    return G, start, N, A

def alpha(G):
    # Exact frontier DP on the actual edge list, independent of the coloring.
    last = [max(G[v], default=v) for v in range(len(G))]
    opt = {frozenset(): 0}
    for v in range(len(G)):
        nxt = {}
        for S, score in opt.items():
            T = frozenset(w for w in S if last[w] > v)
            nxt[T] = max(nxt.get(T, -1), score)
            if S.isdisjoint(G[v]):
                U = T | {v} if last[v] > v else T
                nxt[U] = max(nxt.get(U, -1), score + 1)
        opt = nxt
    return opt[frozenset()]

def odd_girth(G):
    # Shortest path from (v,0) to (v,1) in the parity double cover,
    # minimized over v, is the shortest odd cycle length.
    adj = [[2*w + (1 - p) for w in G[v]]
           for v in range(len(G)) for p in (0, 1)]
    best = len(G) + 1
    for v in range(len(G)):
        s = 2*v
        dist = [-1]*len(adj)
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] + 1 >= best:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    if w == s + 1:
                        best = dist[w]
                        break
                    q.append(w)
    return best

samples = {(2, 1), (2, 2), (2, 12), (2, 50), (3, 40), (10, 25), (25, 10)}
cases = sorted(samples | {(k, t) for k in range(2, 9) for t in range(1, 13)})
margins = set()
print("k t | vertices alpha odd_girth | exact_chi_f target_minus_chi_f")
for k, t in cases:
    G, start, N, A = build(k, t)
    assert len(G) == N and nx.check_planarity(G)[0]
    g, a = odd_girth(G), alpha(G)
    assert g == 2*k + 3 and a == A

    full = (1 << N) - 1
    masks = []
    for s in start:
        raw = ((1 << A) - 1) << s
        masks.append((raw & full) | (raw >> N))
    assert all(m.bit_count() == A for m in masks)
    assert all((masks[v] & masks[w]) == 0 for v, w in G.edges)

    # Counting incidences gives chi_f >= N/alpha; masks give chi_f <= N/A.
    chi = Fraction(N, a)
    gap = Fraction(2*k + 1, k) - chi
    assert gap == Fraction(1, k*A)
    margins.add(k*N - (2*k + 1)*a)
    if (k, t) in samples:
        print(k, t, "|", N, a, g, "|", chi, gap)
    if (k, t) == (2, 1):
        print("  starts in construction order (residues mod 12):", start)
print("Verified cases:", len(cases), "; exact margins:", sorted(margins))
```
