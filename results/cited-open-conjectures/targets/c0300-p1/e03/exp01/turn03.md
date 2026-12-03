```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx

# A cyclic binary word of length k defines a planar cubic host on 2k vertices.
# In addition to the outer k-cycle and spokes i--(k+i), join the k+i's of
# each symbol in their cyclic order. Draw one symbol's rim inside, one outside.
# Search spanning subgraphs as well: deleting host edges can expose attachment
# vertices, destroy a Hamilton cycle, and make previously noncofacial triples legal.

def words(k):
    V = (1 << k) - 1
    seen = set()
    for w in range(1 << k):
        if w in seen or not 4 <= w.bit_count() <= k-4:
            continue
        r = int(f"{w:0{k}b}"[::-1], 2)
        for z in (w, r, V^w, V^r):
            for i in range(k):
                seen.add(((z << i) | (z >> (k-i))) & V)
        yield w

def host(k, w):
    E = {(i,(i+1)%k) for i in range(k)} | {(i,k+i) for i in range(k)}
    for side in (0,1):
        R = [k+i for i in range(k) if ((w >> i) & 1) == side]
        E.update(zip(R,R[1:]+R[:1]))
    return tuple(sorted(tuple(sorted(e)) for e in E))

def oracle(n, edges):
    adj = [0]*n
    for i,j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    @lru_cache(None)
    def f(M):
        if not M:
            return 0
        T = M
        pivot = -1
        while T:
            b = T & -T
            T ^= b
            i = b.bit_length()-1
            d = (M & adj[i]).bit_count()
            if d <= 1:
                return 1 + f(M & ~(b | adj[i]))
            if pivot < 0 or d == 3:
                pivot = i
        b = 1 << pivot
        return max(f(M ^ b), 1 + f(M & ~(b | adj[pivot])))
    return adj, f

def search(k, limit):
    t0 = monotonic()
    n = 2*k
    V = (1 << n)-1
    a = 3*n//8
    stats = Counter()
    alpha_hist = Counter()
    deferred = []
    tight_words = []
    for w in words(k):
        E = host(k,w)
        adj,f = oracle(n,E)
        h = f(V)
        alpha_hist[h] += 1
        stats["hosts"] += 1
        if h != a:
            f.cache_clear()
            continue
        tight_words.append(f"{w:0{k}b}")
        # Any still-tight spanning subgraph must keep each individually
        # critical edge. Only a set using both ends can improve after deletion.
        optional = frozenset((i,j) for i,j in E if
                   2 + f(V & ~(adj[i] | adj[j] | (1<<i) | (1<<j))) <= a)
        opts = [tuple(e for e in optional if s in e) for s in range(n)]
        stats["individually removable edges"] += len(optional)
        for S in combinations((s for s in range(n) if opts[s]),3):
            M = sum(1 << s for s in S)
            internal = frozenset(e for e in combinations(S,2) if e in E)
            if not internal <= optional:
                continue
            for u in S:
                for v in range(n):
                    if v in S or not adj[u] & (1 << v):
                        continue
                    # v must keep all three incident edges, hence its
                    # intersection with S is already fixed in the cubic host.
                    if adj[v] & M != 1 << u:
                        continue
                    F = V & ~(M | adj[v] | (1 << v))
                    stats["eligible host pairs"] += 1
                    if f(F) > a-2:
                        continue
                    stats["second test passes in host"] += 1
                    choices = [((None,) if any(s in e for e in internal)
                               else tuple(e for e in opts[s] if v not in e)) for s in S]
                    seen = set()
                    def extend(removed):
                        if removed in seen:
                            return False
                        seen.add(removed)
                        edges = [e for e in E if e not in removed]
                        A,g = oracle(n,edges)
                        b0,c = g(V),g(F)
                        g.cache_clear()
                        if b0 > a or c > a-2:
                            return False
                        stats["both upper bounds hold"] += 1
                        if monotonic()-t0 > limit:
                            deferred.append((w,S,u,v,tuple(sorted(removed))))
                            return False
                        G = nx.Graph()
                        G.add_nodes_from(range(n+1))
                        G.add_edges_from(edges)
                        G.add_edges_from((n,s) for s in S)
                        planar,K = nx.check_planarity(G,counterexample=True)
                        if planar:
                            H = G.subgraph(range(n))
                            def direct(delset):
                                J = H.subgraph(set(H)-set(delset))
                                return max(map(len,nx.find_cliques(nx.complement(J))),default=0)
                            vals = direct(()),direct(S),direct(set(S)|set(H[v])|{v})
                            mw = max(len(I)+(u in I)+(v in I) for I in
                                     nx.find_cliques(nx.complement(G)))
                            assert max(dict(G.degree()).values()) <= 3
                            assert not any(nx.triangles(G).values())
                            assert vals == (a,a,a-2) and 3*(n+3)-8*mw == 1
                            print("HIT", {"edges_G":sorted(tuple(sorted(e)) for e in G.edges()),
                                  "x":n, "S":S, "doubled":(u,v), "alphas":vals,
                                  "W":n+3, "A":mw, "D":1}, flush=True)
                            return True
                        # Every planar descendant must delete an edge of this
                        # particular Kuratowski subdivision, without touching v or x.
                        for i,j in K.edges():
                            e = tuple(sorted((i,j)))
                            if v not in e and e in optional and extend(removed | {e}):
                                return True
                        return False
                    for selection in product(*choices):
                        deleted = internal | {e for e in selection if e is not None}
                        if extend(deleted):
                            return True
        f.cache_clear()
    print("order",n,"host alpha histogram",dict(sorted(alpha_hist.items())),
          "counts",dict(stats),"deferred branches",len(deferred),
          "first deferred",deferred[:2],"tight canonical words",tight_words[:30],
          "tight word count",len(tight_words),flush=True)
    return False

if not search(12,85):
    search(16,155)
```
