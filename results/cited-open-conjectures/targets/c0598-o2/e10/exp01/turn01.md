```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import shutil
from pysat.solvers import Solver

# A minimal witness inside H for one of the required i's.
# Choose nonadjacent a,b in B. Prefer a single j that witnesses the
# second reply for both; otherwise j and k each see the opposite endpoint.
def has_p6(G):
    def extend(path, allowed):
        if len(path) == 6:
            return True
        u = path[-1]
        return any(extend(path + (w,), allowed - G[u].keys() - {w})
                   for w in G[u].keys() & allowed)
    return any(extend((u,), set(G) - {u}) for u in G)

seeds = []
for split in (False, True):
    I = ['i', 'j'] + (['k'] if split else [])
    V = ['v','x'] + I + ['a','b','r']
    edges = [('v','x')] + [('x',z) for z in I] + [
        ('i','a'), ('i','b'), ('a','r'), ('b','r'), ('r','j')]
    if split:
        edges += [('r','k'), ('j','b'), ('k','a')]
    for jk in (range(2) if split else range(1)):
        G = nx.Graph()
        G.add_nodes_from(V)
        G.add_edges_from(edges)
        if jk:
            G.add_edge('j','k')
        if not has_p6(G):
            seeds.append((split,jk,G,I))
            print("seed split,jk:", split,jk, "H edges:",
                  sorted(G.subgraph(set(V)-{'v','x'}).edges()))
print("minimal P6-free witness types", len(seeds))

# Enumerate the restrictions of one additional H vertex to each seed,
# distinguishing whether it belongs to X. This also checks the no-chord
# path routine independently against the induced-subset definition.
for split,jk,G,I in seeds:
    H0 = [u for u in G if u not in ('v','x')]
    tab = Counter()
    for inside in (0,1):
        for m in range(1 << len(H0)):
            G.add_node('t')
            if inside:
                G.add_edge('x','t')
            G.add_edges_from(('t',u) for h,u in enumerate(H0) if m>>h&1)
            bad = has_p6(G)
            brute = any(sorted(d for _,d in S.degree()) == [1,1,2,2,2,2]
                        and nx.is_connected(S)
                        for W in combinations(G,6) for S in [G.subgraph(W)])
            assert bad == brute
            if not bad and max(dict(G.degree()).values()) <= 6:
                tab[inside,m.bit_count()] += 1
            G.remove_node('t')
    print("extensions",split,jk,sorted(tab.items()))
print("local tools:", {u:shutil.which(u) for u in ('g++','geng','nauty-geng','dreadnaut')})
for name in ('cadical195','glucose42','minisat22'):
    try:
        with Solver(name=name) as S:
            print("solver",name,S.solve())
    except Exception as e:
        print("solver",name,type(e).__name__)
```
