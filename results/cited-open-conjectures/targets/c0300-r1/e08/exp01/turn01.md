```python
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.Graph()
for path in [(0,1,2,3,4,0), (4,5,6,0), (6,7,8,1), (8,9,10,2),
             (11,12,13,14,15,11)]:
    nx.add_path(G, path)
G.add_edges_from(zip((3,5,7,9,10), range(11,16)))
assert nx.check_planarity(G)[0] and set(dict(G.degree()).values()) == {3}
assert not any(nx.triangles(G).values())

# Copies are indexed by F_2^2; edge ij uses port bit (i XOR j)-1.
seams = [(i,j,1 << ((i^j)-1)) for i,j in combinations(range(4),2)]
Q = [q for q in product(range(8), repeat=4)
     if all(not (q[i] & q[j] & b) for i,j,b in seams)]
rep = {}
for q in Q:
    rep.setdefault(tuple(q.count(m) for m in range(8)), q)
hist = sorted(rep)
print("ordered compatible quadruples, distinct histograms:", len(Q), len(hist))

def rat(x):
    return F(float(x)).limit_denominator(10**7)

def independent_sets(vertices):
    sets = [0]
    for v in vertices:
        neighbors = sum(1 << u for u in G[v])
        sets += [s | (1 << v) for s in sets if not (s & neighbors)]
    return sets

parent_sets = independent_sets(range(16))
parent_cert = [10533,11600,18772,21578,21650,33445,37513,41514]
assert set(parent_cert) <= set(parent_sets)
assert all(sum(s >> v & 1 for s in parent_cert) == 3 for v in G)
print("parent n, alpha, number of maximum sets:", 16,
      max(s.bit_count() for s in parent_sets),
      sum(s.bit_count() == 6 for s in parent_sets))

examples = []
summary = Counter()
for d in range(16):
    V = sorted(set(G)-{d})
    ports = sorted(G[d])
    pm = sum(1 << v for v in ports)
    sets = independent_sets(V)
    # Within a fixed port mask, adding an available nonport only improves coverage.
    sets = [s for s in sets if all((s >> v & 1) or
            any(s >> u & 1 for u in G[v]) for v in V if not (pm >> v & 1))]
    masks = [sum(((s >> v) & 1) << i for i,v in enumerate(ports)) for s in sets]
    X = np.array([[(s >> v) & 1 for s in sets] for v in V], dtype=int)
    M = (np.arange(8)[:,None] == np.array(masks)[None,:]).astype(int)
    k, h = len(sets), len(hist)
    col = [tuple(v for v in V if s >> v & 1) for s in sets]
    # Minimize triple probability over patch laws before imposing any seams.
    r = linprog(M[7], A_ub=-X, b_ub=np.full(len(V),-3/8),
                A_eq=np.ones((1,k)), b_eq=[1], method="highs-ds")
    assert r.success, r.message
    z = [rat(a) for a in r.x]
    w = dict(zip(V, map(lambda a: rat(-a), r.ineqlin.marginals)))
    assert min(z) >= 0 and sum(z) == 1 and min(w.values()) >= 0
    assert all(sum(a for a,s in zip(z,sets) if s >> v & 1) >= F(3,8) for v in V)
    triple = sum(a for a,m in zip(z,masks) if m == 7)
    assert triple == F(3,8)*sum(w.values()) + min(
        int(m == 7)-sum(w[v] for v in c) for m,c in zip(masks,col))

    # Variables: patch-set masses x, histogram masses y, uniform coverage t.
    E = np.zeros((9,k+h+1),dtype=int)
    E[:8,:k] = 4*M
    E[:8,k:k+h] = -np.array(hist).T
    E[8,k:k+h] = 1
    U = np.zeros((len(V),k+h+1),dtype=int)
    U[:,:k] = -X
    U[:,-1] = 1
    obj = np.zeros(k+h+1)
    obj[-1] = -1
    r = linprog(obj, A_ub=U, b_ub=np.zeros(len(V)), A_eq=E,
                b_eq=[0]*8+[1], method="highs-ds")
    assert r.success, r.message
    x = [(s,m,rat(a)) for s,m,a in zip(sets,masks,r.x[:k]) if a > 0]
    y = [(hh,rat(a)) for hh,a in zip(hist,r.x[k:k+h]) if a > 0]
    t = rat(r.x[-1])
    assert sum(a for _,_,a in x) == sum(a for _,a in y) == 1
    assert min(a for _,_,a in x) >= 0 and min(a for _,a in y) >= 0
    assert all(4*sum(a for _,m,a in x if m == i) == sum(hh[i]*a for hh,a in y)
               for i in range(8))
    assert min(sum(a for s,_,a in x if s >> v & 1) for v in V) == t

    # Independent exact dual check: maximize over the actual 729 ordered tuples.
    w = dict(zip(V, (rat(-a) for a in r.ineqlin.marginals)))
    assert min(w.values()) >= 0 and sum(w.values()) == 1
    best = [max(sum(w[v] for v in c) for m,c in zip(masks,col) if m == i)
            for i in range(8)]
    cap = [max(s.bit_count() for s,m in zip(sets,masks) if m == i) for i in range(8)]
    A = max(sum(best[i] for i in q) for q in Q)
    alpha = max(sum(cap[i] for i in q) for q in Q)
    assert A == 4*t
    print("delete",d,"ports",ports,"min P(111)",str(triple),
          "glued n=60 alpha",alpha,"chi_f",str(1/t))
    summary[str(1/t),str(triple),alpha] += 1
    examples.append((t,len(x)+len(y),d,x,y,w,A))
print("counts by (chi_f, min triple, alpha):", dict(summary))
t,_,d,x,y,w,A = min(examples,key=lambda e:e[:3])
print("exact certificate for a highest-chi_f example; deleted vertex",d)
print("patch set bitmask:mass", [(s,str(a)) for s,_,a in x])
print("compatible quadruple:mass (then uniformly XOR-translate copy indices)",
      [(rep[hh],str(a)) for hh,a in y])
from math import lcm
D = lcm(*(a.denominator for a in w.values()))
print("integer weights per copy", {v:int(D*a) for v,a in w.items() if a},
      "global W",4*D,"global A",int(D*A))
```
