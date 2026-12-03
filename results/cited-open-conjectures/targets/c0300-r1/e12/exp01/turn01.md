```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

C = nx.Graph()
for path in [(0,1,2,3,4,0), (4,5,6,0), (6,7,8,1), (8,9,10,2),
             (11,12,13,14,15,11)]:
    nx.add_path(C, path)
C.add_edges_from(zip((3,5,7,9,10), range(11,16)))
crows = [10533,11600,18772,21578,21650,33445,37513,41514]

R = nx.Graph()
for k in (0,6):
    a,b,u,v,c,d = range(k,k+6)
    for path in [(a,u,b), (a,v,b), (a,c,d,b,c)[:-1], (12,u), (13,v)]:
        nx.add_path(R, path)
R.add_edge(12,13)
rrows = []
for hub, rail in [(12,(3,4)), (12,(0,1)), (12,(0,5)), (13,(2,5)),
                  (13,(0,1)), (13,(1,4)), (None,(2,3,4)), (None,(2,3,5))]:
    rrows.append(sum((1<<v) | (1<<(v+6)) for v in rail) |
                 (0 if hub is None else 1<<hub))

def patch(G, deleted, rows):
    assert all(not ((s>>u)&(s>>v)&1) for s in rows for u,v in G.edges)
    assert all(sum((s>>v)&1 for s in rows) == 3 for v in G)
    ports = sorted(G[deleted])
    H = G.copy()
    H.remove_node(deleted)
    V = sorted(H)
    S = [0]
    for v in V:
        nb = sum(1<<u for u in H[v])
        S.extend([s | (1<<v) for s in S if not s & nb])
    def mask(s):
        return sum(((s>>v)&1)<<i for i,v in enumerate(ports))
    M = np.array([mask(s) for s in S])
    incidence = np.array([[(s>>v)&1 for s in S] for v in V], dtype=np.int8)
    block = np.vstack([incidence, M == np.arange(8)[:,None]])
    return H,V,ports,S,M,block,[mask(s) for s in rows]

patches = {"C-0":patch(C,0,crows), "C-11":patch(C,11,crows),
           "R-x":patch(R,12,rrows)}
perms = list(permutations(range(3)))
rowperms = np.array(list(permutations(range(8))), dtype=np.int8)

def inherited(L,R):
    counts = {}
    for i,j in product(range(3), repeat=2):
        a = ((np.array(L[6])>>i)&1).astype(bool)
        b = (np.array(R[6])>>j)&1
        counts[i,j] = b[rowperms[:,a]].sum(axis=1)
    return counts

def expanded(L,R,perm,lengths):
    G = nx.compose(nx.relabel_nodes(L[0], lambda v:(0,v)),
                   nx.relabel_nodes(R[0], lambda v:(1,v)))
    for i,(j,d) in enumerate(zip(perm,lengths)):
        a,b = (0,L[2][i]),(1,R[2][j])
        nx.add_path(G, [a,b] if d == 1 else [a,(2,i),b])
    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) <= 3
    assert nx.number_of_selfloops(G) == 0 and not any(nx.triangles(G).values())
    return G

def rational(x):
    return F(float(x)).limit_denominator(10**7)

def solve(L,R,perm,lengths):
    # Unnormalized law of mass Q: every patch vertex gets mass exactly 1.
    # A length-2 interior can get mass 1 iff the neither-endpoint cells
    # have total mass >=1. Its mass can then be thinned to exactly 1.
    G = expanded(L,R,perm,lengths)
    middle = [i for i,d in enumerate(lengths) if d == 2]
    cells = [(a,b) for a,b in product(range(8),repeat=2)
             if all(d != 1 or not ((a>>i)&(b>>j)&1)
                    for i,(d,j) in enumerate(zip(lengths,perm)))]
    nl,nr = len(L[3]),len(R[3])
    off = nl+nr
    h1,h2 = len(L[1]),len(R[1])
    shift = h1+8
    E = np.zeros((shift+h2+8, off+len(cells)), dtype=np.int8)
    E[:shift,:nl] = L[5]
    E[shift:,nl:off] = R[5]
    U = np.zeros((len(middle),E.shape[1]),dtype=np.int8)
    avail = []
    for k,(a,b) in enumerate(cells,off):
        E[h1+a,k] = E[shift+h2+b,k] = -1
        free = [not (((a>>i)|(b>>perm[i]))&1) for i in middle]
        avail.append(free)
        U[:,k] = free
    rhs = [1]*h1+[0]*8+[1]*h2+[0]*8
    cost = np.r_[np.zeros(off),np.ones(len(cells))]
    sol = linprog(cost, A_eq=E,b_eq=rhs,A_ub=-U,b_ub=-np.ones(len(middle)),
                  bounds=(0,None),method="highs-ds")
    assert sol.success, sol.message

    # Treat the solver only as a certificate finder.
    ix = np.flatnonzero(sol.x > 0)
    vals = np.array([rational(sol.x[i]) for i in ix], dtype=object)
    assert all(x >= 0 for x in vals)
    assert list(E[:,ix].astype(object) @ vals) == rhs
    assert all(x >= 1 for x in U[:,ix].astype(object) @ vals)
    Q = sum(vals[ix >= off], F(0))
    assert Q > 0

    y = sol.eqlin.marginals
    weights = [max(F(0),rational(x)) for x in
               [*y[:h1],*y[shift:shift+h2], *(-sol.ineqlin.marginals)]]
    D = lcm(*(x.denominator for x in weights))
    w = [int(x*D) for x in weights]
    g = gcd(*w)
    assert g > 0
    w = [x//g for x in w]

    def bymask(P,weights):
        scores = np.asarray(weights,dtype=object) @ P[5][:len(P[1])].astype(object)
        return [max(scores[P[4] == a]) for a in range(8)]
    def maximum(w):
        a = bymask(L,w[:h1])
        b = bymask(R,w[h1:h1+h2])
        return max(a[i]+b[j]+sum(x*f for x,f in zip(w[h1+h2:],free))
                   for (i,j),free in zip(cells,avail))
    A,W = maximum(w),sum(w)
    assert Q*A == W, (Q,A,W)
    alpha = maximum([1]*len(G))
    primal = ([ (L[3][i],str(v)) for i,v in zip(ix,vals) if i < nl ],
              [ (R[3][i-nl],str(v)) for i,v in zip(ix,vals) if nl <= i < off ],
              [ (cells[i-off],str(v)) for i,v in zip(ix,vals) if i >= off ])
    return Q,len(G),alpha,(w,W,A),primal

best = None
for X,Y in [("C-0","C-11"),("C-0","R-x"),("C-11","R-x")]:
    L,Rp = patches[X],patches[Y]
    count = inherited(L,Rp)
    print("PAIR",X,L[2],Y,Rp[2],flush=True)
    for typ in ([(1,1,2)] if Y=="C-11" else [(1,1,2),(1,2,2)]):
        hist,alphas = Counter(),Counter()
        matching_counts = []
        for lengths in sorted(set(permutations(typ))):
            for perm in perms:
                valid = np.ones(len(rowperms),dtype=bool)
                for i,(d,j) in enumerate(zip(lengths,perm)):
                    t8 = count[i,j]
                    valid &= (t8 == 0) if d == 1 else (t8 >= 1)
                matching_counts.append(int(valid.sum()))
                Q,n,alpha,dual,primal = solve(L,Rp,perm,lengths)
                hist[str(Q)] += 1
                alphas[(n,alpha)] += 1
                key = (X,Y,lengths,perm)
                if Q > F(8,3) or 8*alpha < 3*n:
                    print("COUNTEREXAMPLE",key,"n,alpha",n,alpha,
                          "chi_f",Q,"weights,W,A",dual,flush=True)
                if best is None or Q > best[0]:
                    rp = tuple(map(int,rowperms[np.flatnonzero(valid)[0]])) if valid.any() else None
                    best = Q,key,dual,primal,rp
        print(typ,"exact chi_f",dict(hist),"exact (n,alpha)",dict(alphas),
              "inherited-law misses",matching_counts.count(0),
              "compatible row bijections min/max",min(matching_counts),max(matching_counts),
              flush=True)
print("MAXIMUM: chi_f, parameters, (weights,W,A), primal (left,right,table), inherited row bijection")
print(best)
```
