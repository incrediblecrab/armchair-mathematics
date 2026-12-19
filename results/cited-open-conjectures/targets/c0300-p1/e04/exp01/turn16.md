```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()

# Remaining mixed cut: C5 with three consecutive terminals, where the middle
# terminal faces a on the right, and the other two face b,c. Remove a as well
# as C5. The four now-exposed vertices are x,y (a's neighbors), b,c. They
# are distinct since a,b,c were independent. In an attaching disk they occur
# in order x,y,b,c after relabeling x,y and b,c. The only possible existing
# edges between them are xb,xc,yb,yc. Enumerate that pattern, not just
# pairwise distances. No direct exterior edge will be added by a replacement.
#
# For given exterior colors X,Y,B,C let K be the complement of X union Y.
# A must be chosen in K, of mass 3, with AB,AC <=2 and ABC<=1 (eighths).
# These are four necessary and sufficient linear requirements on the law.
def loads(s):
    k = (s & 3) == 0
    return (int(k), int(k and not s & 4), int(k and not s & 8),
            int(k and (s & 12) != 12))

need = (3,1,1,2)

# Independently verify the four inequalities for the palette selection
# problem: n,p,q,t are capacities on K in the four B,C strata. First test
# all rational-polytope vertices, not just integral color assignments.
from itertools import combinations
import sympy as sp

rows = [(tuple(int(i==j) for i in range(4)),0) for j in range(4)]
rows += [((-1,-1,-1,-1),-8),((1,1,1,1),3),((1,0,1,0),1),
         ((1,1,0,0),1),((1,1,1,0),2)]
vcount = 0
seen = set()
for sel in combinations(rows,4):
    M = sp.Matrix([r for r,b in sel])
    if not M.det():
        continue
    f = tuple(map(F,M.inv()*sp.Matrix([b for r,b in sel])))
    if f in seen or any(sum(u*v for u,v in zip(r,f))<b for r,b in rows):
        continue
    seen.add(f)
    n,p,q,t = f
    use_t = max(0,3-n-p-q)
    assert 0<=use_t<=min(1,t)
    available = (n,min(p,2-use_t),min(q,2-use_t),use_t)
    assert sum(available)>=3
    vcount += 1
print("exact four-exterior selection criterion; capacity-polytope vertices",vcount,flush=True)

# Search disk replacements on <=5 new vertices (the removed side plus a has
# 6 vertices). An exterior vertex has at most one new incident edge. Internal
# degree-one vertices impose no useful constraints. Interior cycles, trees,
# and disconnected interiors are allowed. Precompute exact local column sets.
def caps():
    atlas = nx.graph_atlas_g()
    yield 0,(),(-1,)*4
    for n in range(1,6):
        for G in atlas:
            if len(G)!=n or max(dict(G.degree()).values())>3 or any(nx.triangles(G).values()):
                continue
            edges = tuple(sorted(tuple(sorted(e)) for e in G.edges))
            deg = [G.degree(i) for i in range(n)]
            autos = [tuple(f[j] for j in range(n))+(-1,) for f in
                     nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
            for p in product(range(-1,n),repeat=4):
                if any(not 2<=deg[j]+p.count(j)<=3 for j in range(n)):
                    continue
                if any(all(j not in p for j in C) for C in nx.connected_components(G)):
                    continue
                if any(tuple(f[j] for j in p)<p for f in autos):
                    continue
                H = nx.cycle_graph(4)
                H.add_edges_from((4+i,4+j) for i,j in edges)
                H.add_edges_from((i,4+j) for i,j in enumerate(p) if j>=0)
                # A four-rim with a hub on the OTHER side enforces simultaneous
                # exposure of all attachments in the specified cyclic order.
                H.add_edges_from((-1,i) for i in range(4))
                if nx.check_planarity(H)[0]:
                    yield n,edges,p

ports = ((0,2),(0,3),(1,2),(1,3))
def present(D):
    return [ij for j,ij in enumerate(ports) if D>>j&1]

def allowed(cap,D):
    _,_,p = cap
    return all(p[i]<0 or p[i]!=p[j] for i,j in present(D))

@lru_cache(None)
def internal(n,edges):
    return [m for m in range(1<<n) if all(not ((m>>i)&(m>>j)&1) for i,j in edges)]

def matrices(cap,D):
    n,edges,p = cap
    cols = []
    for s in range(16):
        if any((s>>i)&(s>>j)&1 for i,j in present(D)):
            continue
        block = sum(1<<j for j in set(p[i] for i in range(4) if s>>i&1) if j>=0)
        valid = {m for m in internal(n,edges) if not m&block}
        cols.extend((s,m) for m in valid if all(m|(1<<i) not in valid for i in range(n)
                                                if not (m>>i)&1))
    eq = np.array([[1]*len(cols)]+[[(s>>i)&1 for s,m in cols] for i in range(4)])
    ub = np.array([[-((m>>i)&1) for s,m in cols] for i in range(n)]).reshape(n,len(cols))
    obj = np.array([loads(s) for s,m in cols]).T
    return eq,ub,obj

def qv(x):
    return [F(float(v)).limit_denominator(10**7) for v in x]

def lower_bounds(cap,D,certify=False):
    E,B,C = matrices(cap,D)
    d,b = [8,3,3,3,3],[-3]*len(B)
    ans = []
    for c in C:
        sol = linprog(c,A_eq=E,b_eq=d,A_ub=B if len(B) else None,
                      b_ub=b if len(B) else None,method="highs-ds")
        assert sol.success,(cap,D,sol.message)
        if not certify:
            ans.append(sol.fun)
            continue
        y,z = qv(sol.eqlin.marginals),qv(sol.ineqlin.marginals)
        assert all(t<=0 for t in z)
        assert all(sum(a*int(v) for a,v in zip(y,col))
                   +sum(a*int(B[i,j]) for i,a in enumerate(z))<=int(c[j])
                   for j,col in enumerate(E.T))
        val = sum(a*v for a,v in zip(y,d))+sum(a*v for a,v in zip(z,b))
        js = np.flatnonzero(sol.x>0)
        w = qv(sol.x[js])
        assert min(w)>=0 and all(sum(v*int(row[j]) for j,v in zip(js,w))==r
                                 for row,r in zip(E,d))
        assert all(sum(v*int(row[j]) for j,v in zip(js,w))<=r for row,r in zip(B,b))
        assert val==sum(v*int(c[j]) for j,v in zip(js,w))
        ans.append(val)
    return tuple(ans)

# Reflecting the disk interchanges x,y AND b,c. D=0 needs no cap:
# add ab, then separately ac to the unmodified right piece, and average;
# each edge is legal when the respective terminals have no common neighbor.
def refl(D):
    return sum(((D>>j)&1)<<(3-j) for j in range(4))
representatives = [d for d in range(1,16) if d<=refl(d)]
pool = {d:{} for d in representatives}
solved = {}
stats = Counter()

def try_mix(D):
    table = pool[D]
    if not table:
        return
    vs = list(table)
    sol = linprog(np.zeros(len(vs)),A_ub=-np.array(vs).T,b_ub=-np.array(need),
                  A_eq=[np.ones(len(vs))],b_eq=[1],method="highs-ds")
    if not sol.success:
        assert sol.status==2
        return
    inds = np.flatnonzero(sol.x>0)
    weights = qv(sol.x[inds])
    assert min(weights)>=0 and sum(weights)==1
    cert = [(w,table[vs[i]],lower_bounds(table[vs[i]],D,True))
            for i,w in zip(inds,weights)]
    vals = [sum(w*v[j] for w,g,v in cert) for j in range(4)]
    assert all(v>=bound for v,bound in zip(vals,need))
    solved[D] = cert
    print("pattern",D,"certified mixture (weight; n,edges,port-neighbors; four lower bounds)",
          [(str(w),g,tuple(map(str,v))) for w,g,v in cert],flush=True)

last_n = -1
for cap in caps():
    if monotonic()-start>252 or len(solved)==len(representatives):
        break
    if cap[0]!=last_n:
        if last_n>=0:
            for D in representatives:
                if D not in solved:
                    try_mix(D)
        last_n=cap[0]
    for D in representatives:
        if D in solved or not allowed(cap,D):
            continue
        v = tuple(round(z,8) for z in lower_bounds(cap,D))
        stats[D] += 1
        table = pool[D]
        if any(all(a>=b for a,b in zip(u,v)) for u in table):
            continue
        for u in list(table):
            if all(a>=b for a,b in zip(v,u)):
                del table[u]
        table[v] = cap
        try_mix(D)

for D in representatives:
    if D not in solved:
        try_mix(D)
print("remaining patterns (bits xb,xc,yb,yc), modulo disk reflection:",
      [D for D in representatives if D not in solved],
      "checked replacement counts",dict(stats),"elapsed",round(monotonic()-start,1))
print("Only exact verified mixtures exclude configurations. A failed search"
      " for these disk replacements gives no graph counterexample.")
```
