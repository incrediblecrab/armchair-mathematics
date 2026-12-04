```python
import itertools as it
import math
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# a_i=i, b_i=8+i. The supplied census has just one cubic tight core.
C = nx.Graph()
for i in range(8):
    C.add_edges_from([(i, (i+1)%8), (i, 8+i), (8+i, 8+(i+2)%8)])
def independent_masks(vertices):
    masks = [0]
    for v in vertices:
        neighbors = sum(1 << u for u in C[v])
        masks += [s | (1 << v) for s in masks if not s & neighbors]
    return masks

planar, emb = nx.check_planarity(C)
alpha = max(s.bit_count() for s in independent_masks(range(16)))
assert planar and alpha == 6 and set(dict(C.degree()).values()) == {3}
assert not any(nx.triangles(C).values()) and nx.node_connectivity(C) == 3

autos = list(nx.algorithms.isomorphism.GraphMatcher(C, C).isomorphisms_iter())
def edge_image(e, g):
    return tuple(sorted(g[v] for v in e))
orbits = {}
for e in C.edges():
    orbit = {edge_image(e, g) for g in autos}
    orbits[min(orbit)] = len(orbit)

def after(u, v):
    ns = list(emb.neighbors_cw_order(u))
    k = ns.index(v)
    return ns[k+1:] + ns[:k]

rim, stab, vertices, masks = {}, {}, {}, {}
for e in orbits:
    u, v = e
    rim[e] = tuple(after(u,v) + after(v,u))
    stab[e] = [g for g in autos if edge_image(e,g) == e]
    vs = vertices[e] = sorted(set(C)-set(e))
    assert nx.is_connected(C.subgraph(vs)) and len(set(rim[e])) == 4
    # For lower-bound marginals, extend each set maximally without changing
    # its boundary trace. This cannot decrease any old marginal.
    interior = set(vs)-set(rim[e])
    closed = [sum(1 << j for j in {i, *C[i]}) for i in interior]
    masks[e] = [s for s in independent_masks(vs) if all(s & t for t in closed)]

print("core GP(8,2): alpha =", alpha, "edge orbit sizes =", orbits, flush=True)

@cache
def side(e, order):
    return (e, min(tuple(g[v] for v in order) for g in stab[e]))

swaps = [(a,b,c,d) for a,b in [(0,1),(1,0)] for c,d in [(2,3),(3,2)]]
dihedral = {tuple((k+h*i)%4 for i in range(4)) for k in range(4) for h in [-1,1]}
cases = defaultdict(lambda: [0,0])
for e,f in it.product(orbits, repeat=2):
    for pi in it.permutations(range(4)):
        for i,j in it.combinations(range(4),2):
            order = (i,j,*sorted(set(range(4))-{i,j}))
            L = tuple(rim[e][k] for k in order)
            R = tuple(rim[f][pi[k]] for k in order)
            key = min(tuple(sorted((side(e, tuple(L[k] for k in s)),
                                    side(f, tuple(R[k] for k in s))))) for s in swaps)
            mult = orbits[e]*orbits[f]
            cases[key][0] += mult
            if pi in dihedral and j-i in (1,3):
                cases[key][1] += mult
assert sum(a for a,b in cases.values()) == 24**2*24*6
assert sum(b for a,b in cases.values()) == 24**2*8*4

def graph(key):
    (e,L),(f,R) = key
    G = C.subgraph(vertices[e]).copy()
    G.update(nx.relabel_nodes(C.subgraph(vertices[f]), lambda v: v+16))
    for k in range(4):
        a,b = L[k],16+R[k]
        if k < 2:
            G.add_edges_from([(a,32+k),(32+k,b)])
        else:
            G.add_edge(a,b)
    G.add_edge(32,33)
    return G

@cache
def traces(e, order):
    return tuple(sum(((s >> v) & 1) << k for k,v in enumerate(order)) for s in masks[e])

def integerize(values):
    q = [F(float(x)).limit_denominator(10**6) for x in values]
    D = math.lcm(*(x.denominator for x in q))
    return np.array([int(x*D) for x in q], dtype=object), D

def solve(key):
    (e,L),(f,R) = key
    tl,tr = traces(e,L),traces(f,R)
    pairs = [(s,t) for s in sorted(set(tl)) for t in sorted(set(tr)) if not s&t&12]
    n,m = len(tl),len(tr)
    off = n+m
    N = off+len(pairs)+1
    E = np.zeros((33,N), dtype=int)
    U = np.zeros((31,N), dtype=int)
    for k,(edge,T,start) in enumerate([(e,tl,0),(f,tr,n)]):
        for j,(mask,t) in enumerate(zip(masks[edge],T), start):
            E[16*k+t,j] = 1
            U[14*k:14*k+14,j] = [-((mask >> v)&1) for v in vertices[edge]]
    for j,(s,t) in enumerate(pairs,off):
        E[s,j] = E[16+t,j] = -1
        E[32,j] = 1
        A,B = not ((s|t)&1), not ((s|t)&2)
        U[28:,j] = [-int(A),-int(B),-int(A or B)]
    U[28:,-1] = [1,1,2]
    b = np.array([0]*32+[8])
    d = np.array([-3]*28+[0]*3)
    c = np.array([0]*(N-1)+[-1])
    sol = linprog(c, A_ub=csr_matrix(U), b_ub=d, A_eq=csr_matrix(E), b_eq=b,
                  method="highs-ds")
    assert sol.success, (key,sol.message)
    x,D = integerize(sol.x)
    yh,Q = integerize([*sol.eqlin.marginals,*sol.ineqlin.marginals])
    y,h = yh[:33],yh[33:]
    # Check every primal and dual inequality and equal objectives in integers.
    assert min(x)>=0 and all(E@x == b.astype(object)*D) and all(U@x <= d.astype(object)*D), key
    assert max(h)<=0 and all(E.T@y + U.T@h <= c.astype(object)*Q), key
    assert -x[-1]*Q == D*(b@y+d@h), key
    z = F(x[-1],8*D)
    joint = x[off:-1]
    events = tuple(F(-a,8*D) for a in U[28:,off:-1]@joint)
    cert = (8*D, [(s,v) for s,v in zip(masks[e],x[:n]) if v],
            [(s,v) for s,v in zip(masks[f],x[n:off]) if v],
            [(s,t,v) for (s,t),v in zip(pairs,joint) if v])
    return z, events, cert

hist = defaultdict(Counter)
best = None
for key,(raw,inherited) in sorted(cases.items()):
    G = graph(key)
    assert len(G)==30 and set(dict(G.degree()).values())=={3} and not any(nx.triangles(G).values())
    if not nx.check_planarity(G)[0]:
        assert inherited == 0
        continue
    z,events,cert = solve(key)
    hist[z].update(classes=1, planar_descriptions=raw, inherited_descriptions=inherited)
    if z < F(3,8):
        vs = sorted(G)
        S = list(nx.find_cliques(nx.complement(G)))
        M = np.array([[int(v in s) for v in vs] for s in S])
        sol = linprog(-np.ones(len(vs)), A_ub=csr_matrix(M), b_ub=np.ones(len(S)), method="highs-ds")
        assert sol.success
        w,_ = integerize(sol.x)
        w = dict(zip(vs,w))
        assert min(w.values()) >= 0
        H = G.subgraph(set(G)-{32,33})
        def mw(J):
            return max((sum(w[v] for v in s) for s in nx.find_cliques(nx.complement(J))), default=0)
        vals = [mw(H)] + [w[v]+mw(H.subgraph(set(H)-set(G[v]))) for v in (32,33)]
        W = sum(w.values())
        assert 8*max(vals)<3*W
        print("COUNTEREXAMPLE", key, "weights", w, "three maxima", vals, "W", W,
              "gap", 3*W-8*max(vals), flush=True)
        break
    rank = (z,cert[0],sum(map(len,cert[1:])))
    if best is None or rank < best[0]:
        best = (rank,key,events,cert)
else:
    for z,counts in sorted(hist.items()):
        print("optimal common new marginal", str(z), dict(counts))
    print("worst example: ((deleted edge, ports xy then direct), ...) =",best[1])
    print("P(A),P(B),P(union) =",tuple(map(str,best[2])))
    print("certificate: denominator, left/right (local mask,mass), joint (trace,trace,mass) =",best[3])
```
