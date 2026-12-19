```python
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations
from hashlib import sha256
import networkx as nx

# Petersen = KG(5,2). Vertex and edge indices are zero-based, lexicographic.
V = list(combinations(range(5), 2))
E = [(u, v) for u, v in combinations(range(10), 2) if set(V[u]).isdisjoint(V[v])]
assert len(E) == 15
actions = []
for p in permutations(range(5)):
    q = [V.index(tuple(sorted((p[a], p[b])))) for a, b in V]
    actions.append([1 << E.index(tuple(sorted((q[u], q[v])))) for u, v in E])
assert len(set(tuple(a) for a in actions)) == 120

seen = set()
reps = []
for m in range(1 << 15):
    if m in seen:
        continue
    bits = [i for i in range(15) if m >> i & 1]
    orbit = {sum(a[i] for i in bits) for a in actions}
    assert min(orbit) == m and seen.isdisjoint(orbit)
    seen.update(orbit)
    reps.append((m, len(orbit)))
assert len(seen) == 32768 and len(reps) == 396

def build(m):
    # Mask zero denotes the special length-3 seed, NOT the Petersen graph.
    G = nx.Graph()
    G.add_nodes_from(range(10))
    n = 10
    for i, (u, v) in enumerate(E):
        k = 2 if m == 0 and i == 0 else (m >> i) & 1
        nx.add_path(G, [u, *range(n, n+k), v])
        n += k
    assert nx.is_connected(G) and max(dict(G.degree()).values()) == 3
    return G

def packings(dist, radius):
    n = len(dist)
    forbidden = [sum(1 << v for v in range(n) if dist[u][v] <= radius)
                 for u in range(n)]
    by_size = defaultdict(list)
    def visit(chosen, available):
        by_size[chosen.bit_count()].append(chosen)
        while available:
            b = available & -available
            available ^= b
            visit(chosen | b, available & ~forbidden[b.bit_length()-1])
    visit(0, (1 << n)-1)
    return by_size

def bipartition_or_cycle(adj, removed):
    side, parent = {}, {}
    for root in range(len(adj)):
        if removed >> root & 1 or root in side:
            continue
        side[root], parent[root] = 0, None
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if removed >> v & 1:
                    continue
                if v not in side:
                    side[v], parent[v] = 1-side[u], u
                    queue.append(v)
                elif side[v] == side[u]:
                    a, b = [u], [v]
                    while parent[a[-1]] is not None:
                        a.append(parent[a[-1]])
                    while b[-1] not in a:
                        b.append(parent[b[-1]])
                    cycle = a[:a.index(b[-1])+1] + b[-2::-1]
                    assert len(cycle) >= 3 and len(cycle) % 2 == 1
                    assert len(set(cycle)) == len(cycle)
                    assert all(y in adj[x] for x, y in zip(cycle, cycle[1:] + cycle[:1]))
                    return None, cycle
    return side, None

def solve(G):
    n = len(G)
    dist = dict(nx.all_pairs_shortest_path_length(G))
    Cs, Ds = packings(dist, 2), packings(dist, 3)
    adj = [sorted(G[u]) for u in range(n)]
    obstructions = {}
    tested = 0
    for total in range(max(Cs) + max(Ds) + 1):
        for i in range(max(0, total-max(Ds)), min(total, max(Cs))+1):
            for c in Cs[i]:
                for d in Ds[total-i]:
                    if c & d:
                        continue
                    tested += 1
                    removed = c | d
                    if any(not (removed & z) for z in obstructions):
                        continue
                    side, cycle = bipartition_or_cycle(adj, removed)
                    if cycle is not None:
                        obstructions[sum(1 << u for u in cycle)] = cycle
                        continue
                    color = tuple(2 if c >> u & 1 else 3 if d >> u & 1 else side[u]
                                  for u in range(n))
                    assert all(color[u] != color[v] or dist[u][v] > (1,1,2,3)[color[u]]
                               for u, v in combinations(range(n), 2))
                    return color, total, None
    return None, None, (tested, list(obstructions.values()))

hist, weighted = Counter(), Counter()
digest = sha256()
failures = []
print("vertices:", V, "edges:", E)
for m, weight in reps:
    color, total, cert = solve(build(m))
    if color is None:
        failures.append(m)
        print("FAIL mask:", m, "admissible ordered (C,D) pairs:", cert[0],
              "odd cycles (every pair misses at least one):", cert[1])
    else:
        hist[total] += 1
        if m:
            weighted[total] += weight
        digest.update(f"{m}:{''.join(map(str,color))}\n".encode())
        if m in (0, 1):
            print("mask:", m, "verified classes A,B,C,D:",
                  [[u for u, k in enumerate(color) if k == j] for j in range(4)])
print("seeds:", len(reps), "colourable:", sum(hist.values()), "failure masks:", failures)
print("minimum |C|+|D| -> seed count:", sorted(hist.items()))
print("minimum |C|+|D| -> labelled nonzero binary mask count:", sorted(weighted.items()))
print("verified colouring transcript SHA256:", digest.hexdigest())
```
