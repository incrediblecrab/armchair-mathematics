```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

parents = [
    "OhcAKG?@GD?CC@GB?AOQ@",
    "WbgAKG??G??B?I?AC?G_A?G?C?G?_G?H?A?G??cGA?C@??H",
]
seams = [(i,j,1 << ((i^j)-1)) for i,j in combinations(range(4),2)]
Q = [q for q in product(range(8),repeat=4)
     if all(not(q[i]&q[j]&b) for i,j,b in seams)]
rep = {tuple(q.count(m) for m in range(8)):q for q in reversed(Q)}
hist = sorted(rep)
def rat(z):
    return F(float(z)).limit_denominator(10**7)

def patch_columns(g,d):
    V = sorted(set(g)-{d})
    ports = sorted(g[d])
    interior = set(V)-set(ports)
    cols = []
    for m in range(8):
        chosen = [p for i,p in enumerate(ports) if m>>i&1]
        free = interior-set().union(*(set(g[v]) for v in chosen))
        complements = nx.complement(g.subgraph(free))
        for c in (nx.find_cliques(complements) if free else [[]]):
            s = sum(1<<v for v in chosen+c)
            cols.append((m,s))
    return V,ports,sorted(cols)

def solve(V,cols,mode):
    if mode == "no111":
        cols = [(m,s) for m,s in cols if m != 7]
    h = len(hist) if mode == "glued" else 0
    k = len(cols)
    X = np.array([[(s>>v)&1 for m,s in cols] for v in V],dtype=int)
    U = np.zeros((len(V),k+h+1),dtype=int)
    U[:,:k] = -X
    U[:,-1] = 1
    if h:
        E = np.zeros((9,k+h+1),dtype=int)
        for j,(m,s) in enumerate(cols):
            E[m,j] = 4
        E[:8,k:k+h] = -np.array(hist).T
        E[8,k:k+h] = 1
    else:
        E = np.zeros((1,k+1),dtype=int)
        E[0,:k] = 1
    r = linprog([0]*(k+h)+[-1],A_ub=U,b_ub=np.zeros(len(V)),
                A_eq=E,b_eq=[0]*(len(E)-1)+[1],method="highs-ds")
    assert r.success,r.message
    t = rat(r.x[-1])
    x = [(m,s,rat(z)) for (m,s),z in zip(cols,r.x[:k]) if z>0]
    assert sum(z for m,s,z in x)==1 and min(z for m,s,z in x)>=0
    assert min(sum(z for m,s,z in x if s>>v&1) for v in V)==t
    y = []
    if h:
        y = [(rep[hh],rat(z)) for hh,z in zip(hist,r.x[k:k+h]) if z>0]
        assert sum(z for q,z in y)==1 and min(z for q,z in y)>=0
        assert all(4*sum(z for m,s,z in x if i==m)==sum(q.count(i)*z for q,z in y)
                   for i in range(8))
    w = list(map(rat,-r.ineqlin.marginals))
    assert min(w)>=0 and sum(w)==1
    D = lcm(*(z.denominator for z in w))
    w = {v:int(D*z) for v,z in zip(V,w) if z}
    best = [max((sum(z for v,z in w.items() if s>>v&1) for a,s in cols if a==m),
                default=-1) for m in range(8)]
    A = max(sum(best[m] for m in q) for q in Q) if h else max(best)
    W = (4 if h else 1)*D
    assert F(A,W)==t
    return 1/t,x,y,w,A,W

for text in parents:
    g = nx.from_graph6_bytes(text.encode())
    assert nx.check_planarity(g)[0] and set(dict(g.degree()).values())=={3}
    assert not any(nx.triangles(g).values())
    counts = Counter()
    best_example = None
    for d in sorted(g):
        V,P,cols = patch_columns(g,d)
        qp = solve(V,cols,"patch")[0]
        q0 = solve(V,cols,"no111")[0]
        q,x,y,w,A,W = solve(V,cols,"glued")
        cap = [max(s.bit_count() for a,s in cols if a==m) for m in range(8)]
        alpha = max(sum(cap[m] for m in qq) for qq in Q)
        counts[str(qp),str(q0),str(q),alpha]+=1
        print("parent",len(g),"delete",d,"ports",P,"patch",str(qp),
              "patch forbidding 111",str(q0),"glued",str(q),"alpha",alpha,flush=True)
        priority = (q, -(len(x)+len(y)), -W, -d)
        if best_example is None or priority>best_example[0]:
            best_example = priority,(d,P,x,y,w,A,W,cap)
        if 8*A < 3*W:
            print("COUNTEREXAMPLE parent graph6",repr(text),"delete",d,
                  "sorted ports",P,"identical weights per copy",w,
                  "global A,W",A,W,flush=True)
            raise SystemExit
    print("counts (patch chi_f, no111 reciprocal optimum, glued chi_f, glued alpha):",
          dict(counts))
    d,P,x,y,w,A,W,cap = best_example[1]
    print("certificate parent graph6",repr(text),"delete",d,"sorted ports",P,
          "unit-weight per-mask maxima",cap)
    print("patch bitmask masses",[(s,str(z)) for m,s,z in x])
    print("quadruple masses before uniform XOR translation",[(qq,str(z)) for qq,z in y])
    print("nonzero integer weights per copy",w,"global A,W",A,W)
```
