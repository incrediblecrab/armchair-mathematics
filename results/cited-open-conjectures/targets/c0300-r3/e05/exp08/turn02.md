```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

G = nx.Graph()
for i in range(8):
    G.add_edges_from([(i, (i+1)%8), (i, 8+i), (8+i, 8+(i+2)%8)])

def template(H, L, R, target):
    V = sorted(H)
    q = len(target)
    def var(h, v, c):
        return 1 + (h*len(V) + V.index(v))*q + c

    with Solver(name="g3") as sat:
        for h in range(3):
            for v in V:
                xs = [var(h,v,c) for c in range(q)]
                sat.add_clause(xs)
                for a,b in combinations(xs,2):
                    sat.add_clause([-a,-b])
        edges = [((h,v),(h,u)) for h in range(3) for v,u in H.edges]
        # A -> B -> C -> A closes a 3-ring; B -> A permits insertion of AB.
        for h,j in [(0,1),(1,2),(2,0),(1,0)]:
            edges.extend(((h,r),(j,l)) for r,l in zip(R,L))
        for (h,v),(j,u) in edges:
            for c in range(q):
                for d in range(q):
                    if d not in target[c]:
                        sat.add_clause([-var(h,v,c),-var(j,u,d)])
        a,b = next(iter(H.edges))
        sat.add_clause([var(0,a,0)])
        sat.add_clause([var(0,b,min(target[0]))])
        if not sat.solve():
            return None
        model = set(sat.get_model())
        words = [{v: next(c for c in range(q) if var(h,v,c) in model)
                  for v in V} for h in range(3)]
        assert all(words[j][u] in target[words[h][v]] for (h,v),(j,u) in edges)
        return [''.join(str(word[v]) for v in V) for word in words]

pairs = list(combinations(range(5),2))
targets = [
    ('C5', [{(i-1)%5,(i+1)%5} for i in range(5)]),
    ('KG(5,2)', [{j for j,b in enumerate(pairs) if set(a).isdisjoint(b)}
                 for a in pairs])
]
pentagon = {3,4,5,11,13}
for name,x,y,R in [('spoke',0,8,[10,14]), ('outer',0,1,[9,2]),
                   ('inner',8,10,[2,12])]:
    H = G.copy()
    H.remove_nodes_from([x,y])
    L = sorted(set(G[x])-{y})
    V = sorted(H)
    assert nx.is_isomorphic(H.subgraph(pentagon), nx.cycle_graph(5))
    sets = [set()] + [set(c) for c in nx.enumerate_all_cliques(nx.complement(H))]
    def mask(I,P):
        return sum(1<<j for j,v in enumerate(P) if v in I)
    def table(score):
        return [[max(score(I) for I in sets if not (s & mask(I,L)) and mask(I,R)==t)
                 for t in range(4)] for s in range(4)]
    print(name, "V",V, "unit F",table(len), "pentagon F",table(lambda I: len(I & pentagon)))
    for label,target in targets:
        words = template(H,L,R,target)
        print(name,label,words,flush=True)
        if words is not None:
            break
```
