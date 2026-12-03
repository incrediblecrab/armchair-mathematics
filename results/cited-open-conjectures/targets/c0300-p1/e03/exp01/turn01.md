```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import networkx as nx

# All assemblies of three or four K4+ tiles joined by a matching of ports
# on different tiles. Include disconnected cores and parallel tile-to-tile joins.
tile = [(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)]
ports = (4,5,6,7)
aut = [dict(zip(ports,p)) for p in permutations(ports)
       if {p[0],p[1]} in ({4,5},{6,7})]
assign = {d: sorted({min(tuple(g[z] for z in p) for g in aut)
                     for p in permutations(ports,d)}) for d in range(5)}

def alpha_oracle(G):
    n = len(G)
    adj = [sum(1 << y for y in G[x]) for x in range(n)]
    @lru_cache(None)
    def alpha(M):
        if not M:
            return 0
        T = M
        best_d = -1
        while T:
            b = T & -T
            T ^= b
            i = b.bit_length()-1
            d = (M & adj[i]).bit_count()
            if d <= 1:
                return 1 + alpha(M & ~(b | adj[i]))
            if d > best_d:
                pivot, best_d = i, d
        b = 1 << pivot
        return max(alpha(M ^ b), 1 + alpha(M & ~(b | adj[pivot])))
    return adj, alpha

def verify_hit(H, S, u, v, a):
    G = H.copy()
    x = len(G)
    G.add_edges_from((x,s) for s in S)
    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) <= 3
    assert not any(nx.triangles(G).values())
    # Independent verifier: enumerate maximal cliques of the complement.
    A = max(len(I) + (u in I) + (v in I) for I in nx.find_cliques(nx.complement(G)))
    W = len(G) + 2
    assert A == a+1 and 3*W-8*A == 1
    print("HIT", {"edges_G": sorted(tuple(sorted(e)) for e in G.edges()),
                  "x": x, "S": S, "doubled": (u,v), "a": a,
                  "A": A, "W": W, "D": 3*W-8*A}, flush=True)

def test(H, counts, hist):
    if not nx.check_planarity(H)[0]:
        return
    counts["planar presentations"] += 1
    n = len(H)
    V = (1 << n)-1
    adj, alpha = alpha_oracle(H)
    a = alpha(V)
    assert 8*a == 3*n
    low = [s for s in H if H.degree(s) <= 2]
    for S in combinations(low,3):
        M = sum(1 << s for s in S)
        if any(adj[s] & M for s in S):
            continue
        counts["independent triples"] += 1
        H.add_edges_from((n,s) for s in S)
        ok = nx.check_planarity(H)[0]
        H.remove_node(n)
        if not ok:
            continue
        counts["planar triples"] += 1
        b = alpha(V ^ M)
        counts["first test passes"] += int(b == a)
        for u in S:
            for v in H[u]:
                if H.degree(v) != 3 or (adj[v] & M) != 1 << u:
                    continue
                c = alpha(V & ~(M | adj[v] | (1 << v)))
                hist[(a-b,a-c)] += 1
                if b == a and c <= a-2:
                    verify_hit(H,S,u,v,a)
                    return True
    alpha.cache_clear()
    return False

def run(t):
    counts, hist = Counter(), Counter()
    pairs = list(combinations(range(t),2))
    perms = list(permutations(range(t)))
    # An eligible core has at least three unused ports, hence at least four
    # by parity. Quotient edges consume two ports apiece.
    for m in range(2*t-1):
        for edges in combinations_with_replacement(pairs,m):
            incidence = [[j for j,e in enumerate(edges) if i in e] for i in range(t)]
            if max(map(len,incidence)) > 4:
                continue
            if any(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in edges)) < edges
                   for p in perms):
                continue
            counts["quotient multigraphs"] += 1
            for maps in product(*(assign[len(inc)] for inc in incidence)):
                H = nx.Graph()
                H.add_nodes_from(range(8*t))
                H.add_edges_from((8*i+a,8*i+b) for i in range(t) for a,b in tile)
                ends = [[] for _ in edges]
                for i,(inc,ps) in enumerate(zip(incidence,maps)):
                    for j,s in zip(inc,ps):
                        ends[j].append(8*i+s)
                H.add_edges_from(ends)
                counts["presentations"] += 1
                if test(H,counts,hist):
                    return True
    print("n =", 8*t, dict(counts),
          "eligible (S,v) histogram keyed by (a-alpha(H-S), a-alpha(H-S-N[v])):",
          dict(sorted(hist.items())), flush=True)
    return False

for t in (3,4):
    if run(t):
        break
```
