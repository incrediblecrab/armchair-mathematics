```python
import itertools as it
from collections import Counter, defaultdict
import networkx as nx

def edge(u, v):
    return (u, v) if u < v else (v, u)

def edges(G):
    return frozenset(edge(u, v) for u, v in G.edges())

def adj(n, E):
    a = [0] * n
    for u, v in E:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def has_independent(a, mask, k):
    if k <= 0:
        return True
    if mask.bit_count() < k:
        return False
    m = mask
    dmin = 4
    while m:
        b = m & -m
        m ^= b
        v = b.bit_length() - 1
        d = (a[v] & mask).bit_count()
        if d < dmin:
            dmin, pivot = d, v
            if d <= 1:
                break
    b = 1 << pivot
    if dmin <= 1:
        return has_independent(a, mask & ~(b | a[pivot]), k - 1)
    # A maximal independent set meets the pivot's closed neighborhood.
    m = (a[pivot] | b) & mask
    while m:
        b = m & -m
        m ^= b
        v = b.bit_length() - 1
        if has_independent(a, mask & ~(b | a[v]), k - 1):
            return True
        mask ^= b
    return False

def accept(G, reps, buckets):
    n = len(G)
    a = adj(n, edges(G))
    if not all(2 <= x.bit_count() <= 3 for x in a):
        return False
    if any(a[u] & a[v] for u, v in G.edges()):
        return False
    if not nx.is_connected(G) or not nx.check_planarity(G)[0]:
        return False
    key = (G.number_of_edges(), tuple(sorted(
        tuple(sorted(row.values())) for row in
        (Counter(dist.values()) for _, dist in nx.all_pairs_shortest_path_length(G))
    )))
    iso = getattr(nx, "vf2pp_is_isomorphic", nx.is_isomorphic)
    if any(iso(G, H) for H in buckets[key]):
        return False
    k = 3*n//8
    assert has_independent(a, (1 << n)-1, k)
    assert not has_independent(a, (1 << n)-1, k+1)
    buckets[key].append(G)
    reps.append(G)
    print("CORE", n, len(reps), "ports", sum(d == 2 for _, d in G.degree()),
          "bridges", len(list(nx.bridges(G))),
          nx.to_graph6_bytes(G, nodes=range(n), header=False).decode().strip(),
          flush=True)
    return True

def close(seeds, expected):
    reps, buckets = [], defaultdict(list)
    for G in seeds:
        accept(G, reps, buckets)
    for H in reps:
        if len(reps) == expected:
            break
        n = len(H)
        E = edges(H)
        k = 3*n//8
        full = (1 << n)-1
        d = dict(H.degree())
        ports = {u for u in H if d[u] == 2}
        def moves():
            for e in it.combinations(sorted(ports), 2):
                if e not in E:
                    yield (), (e,)
            for e in E:
                yield (e,), ()
                avail = ports | set(e)
                for f in it.combinations(sorted(avail), 2):
                    if f not in E:
                        yield (e,), (f,)
            for e, f in it.combinations(E, 2):
                u, v = e
                x, y = f
                if len({u,v,x,y}) == 4:
                    for p, q in ((edge(u,x),edge(v,y)), (edge(u,y),edge(v,x))):
                        if p not in E and q not in E:
                            yield (e,f), (p,q)
        for rem, add in moves():
            F = E.difference(rem).union(add)
            a = adj(n, F)
            if any(x.bit_count() < 2 for x in a):
                continue
            if any(a[u] & a[v] for u,v in add):
                continue
            # A newly possible (k+1)-set contains both ends of a removed edge.
            if any(has_independent(a, full & ~(a[u]|a[v]|(1<<u)|(1<<v)), k-1)
                   for u, v in rem):
                continue
            J = nx.Graph()
            J.add_nodes_from(range(n))
            J.add_edges_from(sorted(F))
            accept(J, reps, buckets)
    return reps

def bridge_seeds(H, K):
    for u, du in H.degree():
        for v, dv in K.degree():
            if du == dv == 2:
                G = nx.disjoint_union(H, K)
                G.add_edge(list(H).index(u), len(H) + list(K).index(v))
                yield G

B = nx.cycle_graph(8)
B.add_edges_from([(0,4),(1,5)])
R16 = close(bridge_seeds(B,B), 6)
C = nx.from_graph6_bytes(b"Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d")
R24 = close(it.chain([C], *(bridge_seeds(H,B) for H in R16)), 16)
print("Recovered vs reported:", len(R16), "/ 6;", len(R24), "/ 16")
```
