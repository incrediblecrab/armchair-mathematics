```python
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.Graph()
G.add_nodes_from(range(16))
for i, j in combinations(range(16), 2):
    r, c = divmod(i, 4)
    s, d = divmod(j, 4)
    if (r == s or c == d) ^ ((r == c) != (s == d)):
        G.add_edge(i, j)
A = nx.to_numpy_array(G, nodelist=list(range(16)), dtype=int)
bits = lambda c: sum(1 << i for i in c)
tri = [bits(c) for c in nx.find_cliques(G) if len(c) == 3]
ind = [bits(c) for c in nx.find_cliques(nx.complement(G))]
tf = [all(s & t != t for t in tri) for s in range(65536)]
autos = [tuple(1 << p[i] for i in range(16))
         for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]

def rat(x):
    return F(float(x)).limit_denominator(10**6)

def certify(c, cuts):
    res = linprog(-c, A_ub=-cuts, b_ub=np.zeros(len(cuts)),
                  A_eq=[np.ones(len(c))], b_eq=[1], method="highs")
    assert res.success
    v = [rat(u) for u in -res.ineqlin.marginals]
    assert min(v) >= 0
    z = list(map(int,c))
    for k in range(len(cuts)):
        if v[k]:
            z = [a + v[k]*int(b) for a,b in zip(z,cuts[k])]
    return max(z), sum(bool(a) for a in v)

seen = set()
survivors = []
for mask in range(1,65536):
    if mask.bit_count() > 13 or mask in seen or any(tf[mask & ~a] for a in ind):
        continue
    ids = [i for i in range(16) if mask >> i & 1]
    orb = {sum(p[i] for i in ids) for p in autos}
    assert min(orb) == mask
    seen.update(orb)
    B = A[np.ix_(ids,ids)]
    k = len(ids)
    game = linprog([0]*k+[-1], A_ub=np.column_stack((-B,np.ones(k))),
                   b_ub=np.zeros(k), A_eq=[[1]*k+[0]], b_eq=[1],
                   bounds=[(0,None)]*k+[(None,None)], method="highs")
    assert game.success
    w = list(map(rat,game.x[:-1]))
    y = list(map(rat,-game.ineqlin.marginals))
    assert min(w+y)>=0 and sum(w)==sum(y)==1
    deg = lambda u: [sum(int(a)*b for a,b in zip(row,u)) for row in B]
    t = min(deg(w))
    assert t == max(deg(y))
    if t <= F(4,9):
        continue
    survivors.append((mask,len(orb),ids,B))
assert len(survivors)==7

print("mask orbit | vertex-degree LP caps: maximum | density certificates (upper, # nonzero multipliers)")
for mask, mult, ids, B in survivors:
    k = len(ids)
    eye = np.eye(k,dtype=int)
    C = 9*B-4
    i,j = np.triu_indices(k)
    single = np.array([C[a,i]*eye[b,j]+C[a,j]*eye[b,i] for a in range(k) for b in range(k)])
    pair = np.array([C[a,i]*C[b,j]+C[a,j]*C[b,i] for a,b in combinations_with_replacement(range(k),2)])
    caps = [certify(row,C)[0] for row in B]
    caponly = certify(np.array(caps,dtype=float),C)[0] if all(a.denominator==1 for a in caps) else None
    d1 = certify(B[i,j],single)
    d2 = certify(B[i,j],np.vstack([single,pair]))
    assert d2[0] <= F(29,54)
    print(hex(mask), mult, "|", str(max(caps)), "|",
          (str(d1[0]),d1[1]), (str(d2[0]),d2[1]))

# Supply an explicit four-color partition for a standalone report.
for a,b,c,d in combinations(ind,4):
    if a|b|c|d==65535:
        used=0
        parts=[]
        for x in (a,b,c,d):
            parts.append([i for i in range(16) if (x & ~used)>>i & 1])
            used |= x
        print("Four independent color classes:",parts)
        break
```
