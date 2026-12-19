```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
import networkx as nx

def bm(xs):
    return sum(1 << x for x in xs)

def alpha_table(J):
    n = len(J)
    N = [bm(J[i]) for i in range(n)]
    a = bytearray(1 << n)
    for m in range(1, 1 << n):
        b = m & -m
        r = m ^ b
        a[m] = max(a[r], 1 + a[r & ~N[b.bit_length()-1]])
    return N, a

# Generate every possible core, including disconnected cores, without
# using the independence theorem being investigated.
@cache
def census(n, limit):
    if n == 0:
        return [nx.Graph()] if limit >= 0 else []
    if limit <= 0:
        return []
    buckets = defaultdict(list)
    result = []
    for d in range(min(n-1, 3) + 1):
        if d == 3 and n % 2:
            continue
        h = n - d - 1
        for J in census(h, limit-1):
            N, a = alpha_table(J)
            F = (1 << h) - 1
            deg = [x.bit_count() for x in N]
            if sum(max(0, d-v) for v in deg) > 2*d:
                continue
            ports = [i for i in range(h) if deg[i] < 3]
            # Each neighbor of the deleted center has at most two other
            # neighbors and the final minimum degree is d.
            options = [bm(S) for r in range(max(0, d-1), 3)
                       for S in combinations(ports, r)
                       if a[bm(S)] == r and 1+a[F ^ bm(S)] <= limit]
            for A in combinations_with_replacement(options, d):
                if any(not (d <= deg[i]+sum((s >> i) & 1 for s in A) <= 3)
                       for i in range(h)):
                    continue
                unions = [0]
                for s in A:
                    unions += [x | s for x in unions]
                if any(j.bit_count()+a[F ^ u] > limit for j,u in enumerate(unions)):
                    continue
                G = J.copy()
                G.add_nodes_from(range(h,n))
                G.add_edges_from((n-1,h+j) for j in range(d))
                G.add_edges_from((h+j,i) for j,s in enumerate(A)
                                 for i in ports if (s >> i) & 1)
                key = nx.weisfeiler_lehman_graph_hash(G)
                if any(nx.is_isomorphic(G,K) for K in buckets[key]):
                    continue
                if not nx.check_planarity(G)[0]:
                    continue
                buckets[key].append(G)
                result.append(G)
    return result

cores = census(13,5)
g6 = lambda G: nx.to_graph6_bytes(G, header=False).strip().decode()
stats = Counter()
for H in cores:
    N, a = alpha_table(H)
    assert a[-1] == 5 and not any(nx.triangles(H).values()) and max(map(int.bit_count,N)) <= 3
    stats[(H.number_of_edges(), nx.number_connected_components(H))] += 1
print("all order-13 cores, by (edges, components):", sorted(stats.items()))
print("number of core isomorphism classes:", len(cores))
print("graph6 representatives in search order:", [g6(H) for H in cores])
```
