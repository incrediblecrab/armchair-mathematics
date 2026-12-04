```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# An ordinary C19 prism has only 19 square faces. The supplied text does
# not specify its caps. Test an explicit 22-child completion: add a hub
# in each 19-gon, with two gaps of length 2 and three of length 5 between
# successive spokes. These give two squares and three heptagons per cap.
# Up to dihedral symmetry there are two gap orders; test both and every offset.
n = 19
orders = [(2, 2, 5, 5, 5), (2, 5, 2, 5, 5)]
def tile(i, j, offset):
    G = nx.Graph()
    squares = []
    for a in range(n):
        b = (a + 1) % n
        G.add_edges_from([(a, b), (a+n, b+n), (a, a+n)])
        squares.append((a, b, b+n, a+n))
    for layer, gaps, start in [(0, orders[i], 0), (1, orders[j], offset)]:
        hub = 38 + layer
        a = start
        for g in gaps:
            v = lambda t: 19*layer + t % 19
            G.add_edge(hub, v(a))
            if g == 2:
                squares.append((hub, v(a), v(a+1), v(a+2)))
            a += g
    assert len(squares) == 23
    return G, squares

def odd_girth(G):
    D = nx.Graph()
    for u,v in G.edges:
        for b in range(2):
            D.add_edge((u,b),(v,1-b))
    return min(nx.shortest_path_length(D,(u,0),(u,1)) for u in G)

def profiles(G, faces):
    # One (5:2)-coloring for each extreme point suffices for the ENTIRE
    # rational polygon, by taking disjoint unions of palettes. A failed
    # SAT test only excludes this denominator, not larger denominators.
    def lit(v,c):
        return 5*v+c+1
    cnf = []
    for v in G:
        for triple in combinations(range(5), 3):
            cnf.append([-lit(v,c) for c in triple])
        for four in combinations(range(5), 4):
            cnf.append([lit(v,c) for c in four])
    for u,v in G.edges:
        cnf.extend([[-lit(u,c),-lit(v,c)] for c in range(5)])
    choices = [
        [(0,1),(2,3),(0,1),(2,3)], # (0,0)
        [(0,1),(2,3),(0,4),(2,3)], # (1,0)
        [(0,1),(2,3),(0,1),(2,4)], # (0,1)
    ]
    masks = []
    with Solver(name='g4', bootstrap_with=cnf) as s:
        for face in faces:
            mask = 0
            for t, sets in enumerate(choices):
                if s.solve(assumptions=[lit(v,c) for v,p in zip(face,sets) for c in p]):
                    model = set(s.get_model())
                    phi = {v: {c for c in range(5) if lit(v,c) in model} for v in G}
                    assert all(len(p)==2 for p in phi.values())
                    assert all(phi[u].isdisjoint(phi[v]) for u,v in G.edges)
                    assert [phi[v] for v in face] == list(map(set,sets))
                    mask |= 1 << t
            masks.append(mask)
    return masks

for i in range(2):
    for j in range(2):
        counts, examples, Girth = Counter(), {}, Counter()
        for d in range(19):
            G,F = tile(i,j,d)
            assert nx.check_planarity(G)[0]
            Girth[odd_girth(G)] += 1
            for f,m in enumerate(profiles(G,F)):
                counts[m] += 1
                examples.setdefault(m,(d,f))
        print("gap orders",i,j,"odd girths",dict(Girth),"profile masks",dict(counts),
              "first (offset,outer face) per mask",examples,flush=True)
```
