```python
from itertools import combinations, product
from fractions import Fraction as F
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, vstack

C = nx.cycle_graph(5)
for path in [(4,5,6,0), (6,7,8,1), (8,9,10,2), (11,12,13,14,15,11)]:
    nx.add_path(C, path)
C.add_edges_from(zip(range(11,16), (3,5,7,9,10)))
P = [(3,12,15), (1,4,6), (0,3,9), (5,6,3)]
assert all(set(C[v]) == set(P[i]) for i,v in enumerate((11,0)))
R = nx.Graph()  # y=0; each rail is ordered a,b,u,v,c,d
for k in (1,7):
    a,b,u,v,c,d = range(k,k+6)
    R.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,v)])
L = nx.cycle_graph(5)
L.add_edges_from([(0,5),(1,6)])
G = [C.subgraph(set(C)-{11}).copy(), C.subgraph(set(C)-{0}).copy(), R, L]
E = list(combinations(range(4),2))
N = [[j for j in range(4) if j != i] for i in range(4)]
J = nx.Graph()
for i,g in enumerate(G):
    J.add_edges_from(((i,u),(i,v)) for u,v in g.edges)
for i,j in E:
    J.add_edge((i,P[i][N[i].index(j)]), (j,P[j][N[j].index(i)]))
assert nx.check_planarity(J)[0] and max(dict(J.degree()).values()) <= 3
assert not any(nx.triangles(J).values())
print("Increasing-order join: vertices, edges =", len(J), J.number_of_edges())

T = []
for state in product(range(3), repeat=6):
    m = [0]*4
    for (i,j),s in zip(E,state):
        if s == 1: m[i] |= 1 << N[i].index(j)
        if s == 2: m[j] |= 1 << N[j].index(i)
    T.append(tuple(m))
assert len(set(T)) == 729

S, M = [], []
for g,ports in zip(G,P):
    adj = {v:sum(1<<w for w in g[v]) for v in g}
    sets = [0]
    for v in sorted(g):
        sets += [s | (1<<v) for s in sets if not s & adj[v]]
    # Within each exact mask, adding eligible nonports only improves coverage.
    sets = [s for s in sets if all(s & ((1<<v)|adj[v]) for v in set(g)-set(ports))]
    S.append(sets)
    M.append([sum(((s>>v)&1)<<k for k,v in enumerate(ports)) for s in sets])

def optimum_weight(weights):
    B = [[max(sum(w[v] for v in g if s>>v&1)
              for s,ms in zip(sets,masks) if ms == m) for m in range(8)]
         for g,sets,masks,w in zip(G,S,M,weights)]
    return max(sum(B[i][m] for i,m in enumerate(t)) for t in T)

alpha = optimum_weight([{v:1 for v in g} for g in G])
print("Exact unit-weight alpha, 8alpha-3n =", alpha, 8*alpha-3*len(J))

def dot_rows(matrix, vector):
    mat = matrix.tocsr()
    return [sum(int(a)*vector[j] for j,a in zip(mat.indices[lo:hi],mat.data[lo:hi])
                if vector[j]) for lo,hi in zip(mat.indptr,mat.indptr[1:])]

def solve(symmetric):
    starts = [729]
    for sets in S:
        starts.append(starts[-1]+len(sets))
    p = starts[-1]
    eq = lil_matrix((33 + (16 if symmetric else 0), p+1), dtype=int)
    verts = [(i,v) for i,g in enumerate(G) for v in sorted(g)]
    ub = lil_matrix((len(verts),p+1), dtype=int)
    eq[0,:729] = 1
    for j,t in enumerate(T):
        for i,m in enumerate(t):
            eq[1+8*i+m,j] = -1
    for i,ms in enumerate(M):
        for j,m in enumerate(ms,starts[i]):
            eq[1+8*i+m,j] = 1
    for r,(i,v) in enumerate(verts):
        ub[r,p] = 1
        for j,s in enumerate(S[i],starts[i]):
            if s>>v&1: ub[r,j] = -1
    if symmetric:
        # Each patch has its own law, invariant under relabeling its three ports.
        # A feasible table then works for every assignment, not just this ordering.
        r = 33
        for i in range(4):
            for m,k in [(1,2),(1,4),(3,5),(3,6)]:
                for j,t in enumerate(T):
                    if t[i] == m: eq[r,j] = 1
                    if t[i] == k: eq[r,j] = -1
                r += 1
    eq,ub = eq.tocsr(),ub.tocsr()
    b = [1]+[0]*(eq.shape[0]-1)
    c = [0]*p+[-1]
    res = linprog(c,A_eq=eq,b_eq=b,A_ub=ub,b_ub=np.zeros(len(verts)),method="highs-ds")
    assert res.success, res.message
    rat = lambda values: [F(float(a)).limit_denominator(10**6) for a in values]
    x,y,h = map(rat,(res.x,res.eqlin.marginals,res.ineqlin.marginals))
    primal = min(x)>=0 and dot_rows(eq,x)==b and max(dot_rows(ub,x))<=0
    dual = max(h)<=0 and all(a<=z for a,z in
                             zip(dot_rows(vstack([eq,ub]).T,y+h),c)) and y[0]==-x[p]
    print("Port-symmetric" if symmetric else "Increasing order",
          "p =",x[p],"q =",1/x[p],"exact primal, dual =",primal,dual,flush=True)
    if primal:
        print("Table support =",sum(bool(a) for a in x[:729]),
              "local support sizes =", [sum(bool(a) for a in x[l:r])
                                        for l,r in zip(starts,starts[1:])])
    if not symmetric and dual:
        d = lcm(*(w.denominator for w in h))
        weights = [{} for _ in G]
        for (i,v),w in zip(verts,h):
            weights[i][v] = int(-d*w)
        W = sum(map(sum,(w.values() for w in weights)))
        A = optimum_weight(weights)
        print("Integer weights in ascending local vertex order:",
              [list(w.values()) for w in weights], "W,A =",W,A)
        assert F(A,W)==x[p]
    if symmetric and primal and x[p]>=F(3,8):
        print("Universal table (four masks, mass):",
              [(T[j],str(x[j])) for j in range(729) if x[j]])
        for i in range(4):
            print("Local law",i,"(vertex bitset, mass):",
                  [(s,str(x[j])) for j,s in enumerate(S[i],starts[i]) if x[j]])

solve(False)
solve(True)
```
