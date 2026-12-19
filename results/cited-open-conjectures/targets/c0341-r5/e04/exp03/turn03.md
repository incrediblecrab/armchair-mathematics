```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Glucose3

P = nx.empty_graph(6)
for (u,v), L in zip([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],
                    [3,3,3,3,2,2,1,1,2]):
    j = len(P)
    nx.add_path(P,[u,*range(j,j+L-1),v])
N = nx.path_graph(3)
nx.add_path(N,[0,3,4,5,6,7])
N.add_edges_from((u,v) for u in (2,7) for v in (8,9))
nx.add_path(N,[8,10,11,12,13,14,15,9])
pieces = {"P":P, "P-34":P.copy(), "P-4h":P.copy(), "N1":N}
pieces["P-34"].remove_edge(3,4)
pieces["P-4h"].remove_edge(4,16)

def var(v,c):
    return 7*v+c+1

def encoding(g):
    for v in g:
        for cs in combinations(range(7),4):
            yield [-var(v,c) for c in cs]  # at most three
        for cs in combinations(range(7),5):
            yield [var(v,c) for c in cs]   # at most four omitted
    for u,v in g.edges():
        for c in range(7):
            yield [-var(u,c),-var(v,c)]

def witness(solver,g,u,v,D):
    # All ordered pairs of triples at distance D are equivalent by permutation.
    A = {0,1,2}
    B = set(range(3-D)) | set(range(3,3+D))
    fixed = [var(i,c) if c in S else -var(i,c)
             for i,S in ((u,A),(v,B)) for c in range(7)]
    if not solver.solve(assumptions=fixed):
        return None
    positive = set(t for t in solver.get_model() if t>0)
    T = [sum(1<<c for c in range(7) if var(i,c) in positive) for i in range(len(g))]
    assert all(t.bit_count()==3 for t in T)
    assert all(not T[i]&T[j] for i,j in g.edges())
    assert (T[u]&T[v]).bit_count()==3-D
    return T

for name,(u,v) in [("P-34",(3,4)),("P-4h",(4,16))]:
    g = pieces[name]
    with Glucose3(bootstrap_with=list(encoding(g))) as solver:
        for joint in (0,1):
            t = witness(solver,g,u,v,3-joint)
            print(name,"joint",joint,"7:3 witness (hex masks in vertex order)",
                  " ".join(f"{z:02x}" for z in t) if t else None,flush=True)

left_good = right_good = 0
for name,g in pieces.items():
    autos = list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    unseen = set(combinations(range(len(g)),2))
    distances = Counter()
    failures = []
    nl = nr = 0
    with Glucose3(bootstrap_with=list(encoding(g))) as solver:
        while unseen:
            u,v = min(unseen)
            orbit = {tuple(sorted((p[u],p[v]))) for p in autos}
            unseen -= orbit
            h = g.copy()
            h.add_edge(u,v)
            if not nx.check_planarity(h)[0]:
                continue
            ds = tuple(D for D in range(4) if witness(solver,g,u,v,D) is not None)
            distances[ds] += len(orbit)
            if any(d>=1 for d in ds):
                nl += len(orbit)
            else:
                failures.append(("left",u,v,ds))
            # A common neighbor is safe iff no odd terminal path has length <=5.
            if not any((len(p)-1)%2 for p in nx.all_simple_paths(g,u,v,cutoff=5)):
                if 0 in ds:
                    nr += len(orbit)
                else:
                    failures.append(("right",u,v,ds))
    left_good += nl
    right_good += nr
    print(name,"attained integral D sets:",sorted(distances.items()),
          "left/right with integral gluing witness",nl,nr,"exceptional reps",failures,
          flush=True)
print("ordered joins certified directly at palette 7:3",left_good*right_good)
```
