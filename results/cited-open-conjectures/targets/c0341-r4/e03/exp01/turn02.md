```python
# Does any admissible extension change chi_f at all, even with nonunit weights?
import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

C = nx.cycle_graph(4)
C.add_edges_from([(2,4),(2,5),(4,7),(5,7),(6,9),(6,8),(7,8),(7,9)])
paths = [[4,*range(10,20),5], [8,*range(20,30),9], [0,*range(30,36),6]]
for p in paths:
    nx.add_path(C,p)

def label(r,u):
    return (u+r)%4 if u < 4 else u+32*r

H = nx.compose(C, nx.relabel_nodes(C, lambda u:label(1,u)))
assert (len(H),H.number_of_edges()) == (68,78)

# Find a coloring of one cap at the control ratio, with a rotation-invariant
# seam law. A mask records a color's appearances on the ten path endpoints.
edges = list(C.subgraph(range(10)).edges)
masks = [m for m in range(1024)
         if all(not ((m >> u) & (m >> v) & 1) for u,v in edges)]
seam = {0:0,1:3,2:3,4:3,8:3,5:28,10:28}
eq = [[int((m & 15) == s) for m in masks] for s in seam]
eq += [[(m >> u) & 1 for m in masks] for u in range(4,10)]
rhs = list(seam.values()) + [31]*6
overlap = [[(m >> p[0]) & (m >> p[-1]) & 1 for m in masks] for p in paths]
limits = [6*((len(p)-2)//2) for p in paths]
res = linprog(np.zeros(len(masks)), A_eq=eq, b_eq=rhs, A_ub=overlap,
              b_ub=limits, bounds=(0,None), method="highs")
assert res.success, res.message
mass = [Fraction(float(x)).limit_denominator(10**6) for x in res.x]
assert all(x >= 0 for x in mass)
assert all(sum(a*x for a,x in zip(row,mass)) == b for row,b in zip(eq,rhs))
assert all(sum(a*x for a,x in zip(row,mass)) <= b for row,b in zip(overlap,limits))
q = lcm(*(x.denominator for x in mass))
a,b = 68*q,31*q
print("cap endpoint mask multiplicities", [(hex(m),int(q*x)) for m,x in zip(masks,mass) if x],
      "palette", (a,b))

P = {u:set() for u in range(10)}
palette = set(range(a))
start = 0
for m,x in zip(masks,mass):
    end = start+int(q*x)
    for u in P:
        if m >> u & 1:
            P[u].update(range(start,end))
    start = end
assert start == a

# In two edges replace up to a-2b colors. Replace precisely the colors
# shared with the terminal set, then take the last edge to that set.
for p in paths:
    terminal = P[p[-1]]
    for i in range(0,len(p)-2,2):
        X = P[p[i]]
        remove = set(sorted(X & terminal)[:a-2*b])
        add = set(sorted(palette - (X | terminal))[:len(remove)])
        Y = (X-remove) | add
        P[p[i+1]] = set(sorted(palette - (X | Y))[:b])
        P[p[i+2]] = Y
assert all(len(P[u]) == b for u in C)
assert all(P[u].isdisjoint(P[v]) for u,v in C.edges)

def groups(r):
    g = defaultdict(list)
    for c in range(a):
        s = sum(1 << label(r,u) for u in range(4) if c in P[u])
        g[s].append(c)
    return g

g0,g1 = groups(0),groups(1)
assert {s:len(t) for s,t in g0.items()} == {s:len(t) for s,t in g1.items()}
perm = {x:y for s in g1 for x,y in zip(g1[s],g0[s])}
color = P.copy()
for u in C:
    v = label(1,u)
    T = {perm[c] for c in P[u]}
    assert v not in color or color[v] == T
    color[v] = T
assert all(len(color[v]) == b for v in H)
assert all(color[u].isdisjoint(color[v]) for u,v in H.edges)

D = nx.Graph()
for u,v in H.edges:
    for s in (0,1):
        D.add_edge((u,s),(v,1-s))
counts = Counter()
exceptions = []
for u in range(68):
    dist = nx.single_source_shortest_path_length(D,(u,0),cutoff=9)
    for v in range(u+1,68):
        if (v,1) in dist:
            continue
        H.add_edge(u,v)
        planar = nx.check_planarity(H)[0]
        H.remove_edge(u,v)
        if not planar:
            continue
        folds = bool(set(H[u]) & set(H[v]))
        available = len(palette - (color[u] | color[v]))
        counts[folds, available >= b] += 1
        if not folds:
            exceptions.append((u,v,available))
assert sum(counts.values()) == 102
print("legal pairs by (common_neighbor, verified_coloring_extends)", sorted(counts.items()))
print("pairs without a common neighbor (u,v,available_colors)",exceptions)
```
