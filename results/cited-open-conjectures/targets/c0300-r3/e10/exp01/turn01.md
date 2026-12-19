```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
import base64, zlib, shutil
import networkx as nx

print("Local generators:", {x: shutil.which(x) for x in
      ("plantri", "geng", "nauty-geng", "buckygen", "shortg")}, flush=True)

def alpha_oracle(G):
    adj = [sum(1 << u for u in G[v]) for v in range(len(G))]
    @lru_cache(None)
    def a(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length() - 1
        rem = mask ^ bit
        return max(a(rem), 1 + a(rem & ~adj[v]))
    return a

def gp(k):
    G = nx.Graph()
    G.add_nodes_from(range(2*k))
    for i in range(k):
        G.add_edges_from(((i, (i+1)%k), (i, k+i), (k+i, k+(i+2)%k)))
    return G

def g6(G):
    return nx.to_graph6_bytes(G, header=False).strip()

def invariant(G):
    profiles = []
    deg = dict(G.degree())
    for v in G:
        hist = Counter((d, deg[u]) for u, d in nx.single_source_shortest_path_length(G, v).items())
        profiles.append(tuple(sorted(hist.items())))
    return tuple(sorted(profiles))

def generate(n, cores):
    full = (1 << n) - 1
    buckets = defaultdict(list)
    queue = deque()
    found = []
    def add(G):
        key = invariant(G)
        bucket = buckets[key]
        if any(nx.is_isomorphic(G, H) for H in bucket):
            return
        bucket.append(G)
        queue.append(G)
        found.append(G)

    seeds = [gp(n//2)]
    if n == 24:
        seeds.append(nx.from_graph6_bytes(b"W`GO[@_?Y??@CA?@??[?G??CGO?A?O??KC?_?_?O?AO???F"))
    for G in seeds:
        assert len(G) == n and nx.is_connected(G)
        assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
        a = alpha_oracle(G)
        assert a(full) == 3*n//8
        a.cache_clear()
        add(G)

    for s in range(8, n//2 + 1, 8):
        for i, A in enumerate(cores[s]):
            for j, B in enumerate(cores[n-s]):
                if 2*s == n and j < i:
                    continue
                G = nx.disjoint_union(A, B)
                for u in range(s):
                    if G.degree(u) == 3:
                        continue
                    for v in range(s, n):
                        if G.degree(v) < 3:
                            H = G.copy()
                            H.add_edge(u, v)
                            add(H)
    while queue:
        G = queue.popleft()
        a = alpha_oracle(G)
        closed = [(1<<v) | sum(1<<u for u in G[v]) for v in range(n)]
        for u, v in list(G.edges()):
            # A larger independent set after deletion must take both ends.
            if 2 + a(full & ~(closed[u] | closed[v])) > 3*n//8:
                continue
            H = G.copy()
            H.remove_edge(u, v)
            if nx.is_connected(H):
                add(H)
        a.cache_clear()
        for u, v in combinations([u for u in G if G.degree(u) < 3], 2):
            if G.has_edge(u, v) or any(t in G[v] for t in G[u]):
                continue
            H = G.copy()
            H.add_edge(u, v)
            if nx.check_planarity(H)[0]:
                add(H)
    return found

cores = {}
for n in (8, 16, 24, 32):
    cores[n] = generate(n, cores)
    print("Connected", n, len(cores[n]), "by edges",
          sorted(Counter(G.number_of_edges() for G in cores[n]).items()), flush=True)

def screen_component(G):
    n = len(G)
    a = alpha_oracle(G)
    k, full = 3*n//8, (1<<n)-1
    sites = [v for v in G if G.degree(v) < 3]
    assert all(G.degree(v) == 2 for v in sites)
    mins, cofacial = [], []
    if a(full ^ sum(1<<v for v in sites)) < k:
        for r in range(1, min(6, len(sites))+1):
            for S in combinations(sites, r):
                b = sum(1<<v for v in S)
                if any(b & h == h for h in mins) or a(full ^ b) == k:
                    continue
                mins.append(b)
                H = G.copy()
                H.add_edges_from((n, v) for v in S)
                if nx.check_planarity(H)[0]:
                    cofacial.append(S)
    a.cache_clear()
    return len(sites), Counter(h.bit_count() for h in mins), cofacial

for n, graphs in cores.items():
    hist, hits, co = Counter(), Counter(), Counter()
    for G in graphs:
        ports, raw, facial = screen_component(G)
        hist[ports] += 1
        hits.update(raw)
        co.update(map(len, facial))
        if facial:
            print("FACIAL", n, g6(G).decode(), facial, flush=True)
    print("Screen", n, "spare-site histogram", sorted(hist.items()),
          "minimal transversals", sorted(hits.items()),
          "cofacial", sorted(co.items()), flush=True)

data = b"\n".join(g6(G) for graphs in cores.values() for G in graphs)
print("Reconstruction archive (zlib/base85 graph6):", base64.b85encode(zlib.compress(data, 9)).decode())
```
