```python
from itertools import combinations, product
from time import monotonic
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Cadical195

# Exhaustive asymmetric test: k=2, one annulus, all 18 path lengths
# independent. Ask if any eligible disk lacks even an integral minimizer U=2.
k = 2
P = [sum(1 << i for i in t) for t in combinations(range(5), 2)]
D = {s: [t for t in P if not s & t] for s in P}
adj = np.array([[int(not (s & t)) for t in P] for s in P])
for l in range(1, 7):
    reach = np.linalg.matrix_power(adj, l) > 0
    for i, s in enumerate(P):
        for j, t in enumerate(P):
            x = (s & t).bit_count()
            assert bool(reach[i, j]) == (x <= l//2 if l%2 else x >= k-l//2)
assert (np.linalg.matrix_power(adj, 4) > 0).all()
assert (np.linalg.matrix_power(adj, 5) > 0).all()

paths = [(12, i) for i in range(6)]
paths += [(i, 6+i) for i in range(6)]
paths += [(i, 6+(i+d)%6) for i in (0, 2, 4) for d in (-1, 1)]
fixed = [(z+i, z+(i+1)%6) for z in (0, 6) for i in range(6)]
fixed += [(13, 6+i) for i in (0, 2, 4)]
G = nx.Graph()
G.add_edges_from(paths+fixed)
assert len(G.edges) == 33 and nx.check_planarity(G)[0]
group = {tuple(sorted(uv)): j for j, uv in enumerate(paths)}
def var(e, l):
    return 3*e+l  # l=1,2,3; all false means free, represented by length 5

# Lengths >=4 are coloring-equivalent and cannot occur in an odd cycle
# of length <7: the complementary path has >=2 edges and, for length 4,
# must be odd. Thus the four choices per edge are exhaustive.
clauses = set()
for e in range(18):
    for a,b in combinations(range(1,4),2):
        clauses.add((-var(e,a),-var(e,b)))

def cycle_clauses(seq):
    es = [group.get(tuple(sorted((u,v))), -1)
          for u,v in zip(seq,seq[1:]+seq[:1])]
    free = sorted(e for e in es if e >= 0)
    nf = len(es)-len(free)
    for ls in product(range(1,4),repeat=len(free)):
        n = nf+sum(ls)
        if n < 7 and n%2:
            clauses.add(tuple(-var(e,l) for e,l in zip(free,ls)))

def visit(seq):
    for v in G[seq[-1]]:
        if v == seq[0] and len(seq) >= 3 and seq[1] < seq[-1]:
            cycle_clauses(seq)
        elif len(seq) < 5 and v > seq[0] and v not in seq:
            visit(seq+[v])
for u in G:
    visit([u])
girth_clauses = len(clauses)-54
solver = Cadical195(bootstrap_with=list(clauses))

rings = []
def ring(seq):
    if len(seq) == 6:
        if not (seq[-1] & seq[0]):
            rings.append(tuple(seq))
        return
    for s in D[seq[-1]] if seq else P:
        ring(seq+[s])
ring([])
assert len(rings) == len(set(rings)) == int(np.trace(np.linalg.matrix_power(adj,6)))

# The minimum possible union is 2. To attain it, all three even outer
# vertices must receive the same pair. Normalize the colors on 6 and 7.
outer = [(3,12,3,a,3,b) for a,b in product(D[3], repeat=2)]
bad = {(e,x): tuple(var(e,l) for l in range(1,4)
                     if not (x <= l//2 if l%2 else x >= k-l//2))
       for e in range(18) for x in range(3)}
def conflicts(e, a, b):
    return bad[e,(a & b).bit_count()]
signatures = set()
for inn in rings:
    heads = {tuple(v for e in range(6) for v in conflicts(e,h,inn[e])) for h in P}
    for out in outer:
        end = tuple(v for e,(i,j) in enumerate(paths[6:],6)
                    for v in conflicts(e,inn[i],out[j-6]))
        for head in heads:
            signatures.add(head+end)
for clause in sorted(signatures):
    solver.add_clause(clause)
print("short odd cycle clauses",girth_clauses,"inner colorings",len(rings),
      "normalized outer colorings",len(outer),"distinct coloring clauses",
      len(signatures),flush=True)

# Partition by the hub spokes at 0 and 1. UNSAT in each of the 16
# branches means coverage of all eligible tuples, not a random sample.
def assumptions(e,l):
    return [var(e,l)] if l else [-var(e,j) for j in range(1,4)]
start = monotonic()
stats = Counter()
for a,b in product(range(4),repeat=2):
    solver.conf_budget(180000)
    ans = solver.solve_limited(assumptions=assumptions(0,a)+assumptions(1,b))
    stats[str(ans)] += 1
    print("spoke choices",a,b,"SAT",ans,"elapsed",round(monotonic()-start,1),flush=True)
    if ans:
        model = set(solver.get_model())
        L = [next((l for l in range(1,4) if var(e,l) in model),5)
             for e in range(18)]
        H = nx.Graph()
        H.add_edges_from(fixed)
        for e,((u,v),l) in enumerate(zip(paths,L)):
            nx.add_path(H,[u]+[(e,j) for j in range(1,l)]+[v])
        cover = nx.Graph()
        for u,v in H.edges:
            for p in (0,1):
                cover.add_edge((u,p),(v,1-p))
        og = min((nx.shortest_path_length(cover,(u,0),(u,1)) for u in H
                  if nx.has_path(cover,(u,0),(u,1))),default=None)
        assert og is None or og >= 7
        print("NO INTEGRAL U=2; fractional LP still needed:",L,"odd girth",og,flush=True)
        break
    if monotonic()-start > 185:
        break
print("partition statuses",dict(stats),flush=True)
solver.delete()
```
