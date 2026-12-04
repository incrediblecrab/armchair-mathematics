```python
from fractions import Fraction as Q
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.Graph()
G.add_nodes_from(range(6))
for (u,v), length in zip([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],
                          [3,3,3,3,2,2,1,1,2]):
    j = len(G)
    nx.add_path(G, [u, *range(j,j+length-1), v])
assert len(G) == 17 and nx.check_planarity(G)[0]
face = [3,4,16,5]
assert all(G.has_edge(u,v) for u,v in zip(face,face[1:]+face[:1]))

def columns(H):
    n = len(H)
    adj = [sum(1<<j for j in H[i]) for i in range(n)]
    masks = [0]
    for i in range(n):
        masks += [s | (1<<i) for s in masks if not s & adj[i]]
    s = np.array(masks, dtype=np.int64)
    M = np.vstack([np.ones(len(s),dtype=np.int64),
                   (s >> np.arange(n)[:,None]) & 1])
    return s, M

def integerize(values):
    f = [Q(float(x)).limit_denominator(10**6) for x in values]
    d = lcm(*(x.denominator for x in f))
    return d, [int(d*x) for x in f]

def exact_min(M, c):
    b = np.array([7]+[3]*(M.shape[0]-1), dtype=np.int64)
    r = linprog(c, A_eq=M, b_eq=b, bounds=(0,None), method="highs-ds")
    assert r.success, r.message
    idx = np.flatnonzero(r.x > 1e-10)
    p, x = integerize(r.x[idx])
    q, y = integerize(r.eqlin.marginals)
    X = np.array(x,dtype=object)
    Y = np.array(y,dtype=object)
    assert min(x)>=0 and np.all(M[:,idx] @ X == p*b.astype(object))
    assert np.all(Y @ M <= q*c.astype(object))
    val = Q(int(c[idx] @ X), p)
    assert val == Q(int(Y @ b), q)
    return val, (p, list(zip(idx.tolist(),x))), (q,y)

for u,v in zip(face,face[1:]+face[:1]):
    H = G.copy()
    H.remove_edge(u,v)
    paths = [len(p)-1 for p in nx.all_simple_paths(H,u,v)]
    s,M = columns(H)
    joint = M[1+u]*M[1+v]
    lo, pl, dl = exact_min(M,joint)
    neg_hi, ph, dh = exact_min(M,-joint)
    print("edge", (u,v), "min traversal (odd,even)", tuple(min(t for t in paths if t%2==r) for r in (1,0)),
          "independent sets",len(s), "exact overlap range",(str(lo),str(-neg_hi)))
    if u==3 or v==16 and u==4:
        for name,(den,sol) in [("min",pl),("max",ph)]:
            print(name,"primal denominator",den,"(hex independent-set mask,numerator)",
                  [(format(s[i],"x"),z) for i,z in sol])
        print("max certificate: q, dual numerators for minimizing -joint",dh)
```
