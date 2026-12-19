```python
from itertools import combinations, permutations
from math import comb
import networkx as nx
from pysat.solvers import Minisat22

def cubic_bases(n):
    # Number vertices in discovery order. When processing v, its previously
    # undiscovered neighbours may therefore be given consecutive labels.
    adj = [set() for _ in range(n)]
    reps = {}
    def visit(v, discovered):
        if v == n:
            G = nx.from_dict_of_lists(dict(enumerate(adj)))
            key = tuple(sorted(nx.triangles(G).values()))
            bucket = reps.setdefault(key, [])
            if not any(nx.is_isomorphic(G, H) for H in bucket):
                bucket.append(G)
            return
        if v == discovered:
            return
        need = 3 - len(adj[v])
        available = [w for w in range(v+1, discovered) if len(adj[w]) < 3]
        for fresh in range(min(need, n-discovered)+1):
            for old in combinations(available, need-fresh):
                added = old + tuple(range(discovered, discovered+fresh))
                for w in added:
                    adj[v].add(w)
                    adj[w].add(v)
                visit(v+1, discovered+fresh)
                for w in added:
                    adj[v].remove(w)
                    adj[w].remove(v)
    visit(0, 1)
    return [G for bucket in reps.values() for G in bucket]

def four(G):
    x = lambda v, c: 1 + 4*v + c
    F = []
    for v in G:
        F.append([x(v,c) for c in range(4)])
        F.extend([-x(v,a), -x(v,b)] for a,b in combinations(range(4),2))
        u,w,t = G[v]
        F.extend([-x(u,c),-x(w,c),-x(t,c)] for c in range(4))
        F.extend([-x(u,a),-x(w,b),-x(t,c)] for a,b,c in permutations(range(4),3))
    for u,v in G.edges:
        F.extend([-x(u,c),-x(v,c)] for c in range(4))
    with Minisat22(bootstrap_with=F) as s:
        if not s.solve():
            return False
        m = set(s.get_model())
        colour = {v:next(c for c in range(4) if x(v,c) in m) for v in G}
        assert all(colour[u] != colour[v] for u,v in G.edges)
        assert all(len({colour[u] for u in G[v]}) == 2 for v in G)
        return True

def loopless_quotient(G):
    V = sorted(G)
    eq = {p:i for i,p in enumerate(combinations(V,2),1)}
    def e(u,v):
        return eq[tuple(sorted((u,v)))]
    F = [[-e(u,v)] for u,v in G.edges]
    for v in V:
        P = [e(u,w) for u,w in combinations(G[v],2)]
        F.append(P)
        F.extend([-a,-b] for a,b in combinations(P,2))
    for u,v,w in combinations(V,3):
        a,b,c = e(u,v), e(u,w), e(v,w)
        F.extend(([-a,-b,c],[-a,b,-c],[a,-b,-c]))
    with Minisat22(bootstrap_with=F) as s:
        if not s.solve():
            return False
        m = set(s.get_model())
        d = nx.utils.UnionFind(V)
        for v in V:
            for a,b in combinations(G[v],2):
                if e(a,b) in m:
                    d.union(a,b)
        assert all(d[a] != d[b] for a,b in G.edges)
        assert all(len({d[a] for a in G[v]}) == 2 for v in V)
        return True

def describe(G):
    tri = sum(nx.triangles(G).values())//3
    sq = sum(comb(len(set(G[u]) & set(G[v])),2)
             for u,v in combinations(G,2))//2
    edges = sorted(tuple(sorted(p)) for p in G.edges)
    return {"triangles":tri, "squares":sq, "loopless":loopless_quotient(G), "edges":edges}

bases = cubic_bases(10)
assert len(bases) == 19
bad = [G for G in bases if not four(G)]
print("Order-10 base identification:", len(bases), "connected cubic types;", len(bad), "four-UNSAT")
for G in bad:
    print(describe(G))

H = nx.complete_graph(4)
for t,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
    H.remove_edge(a,b)
    H.add_edges_from([(a,t),(t,b),(t,t+5)])
nx.add_cycle(H,range(9,14))
assert nx.is_connected(H) and all(d==3 for _,d in H.degree())
print("Order-14 obstruction from log: four =", four(H), describe(H))
```
