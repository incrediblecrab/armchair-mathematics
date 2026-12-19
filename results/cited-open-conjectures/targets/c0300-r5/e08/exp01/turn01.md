```python
from pathlib import Path
import tempfile, sys, os

work = Path(tempfile.mkdtemp(prefix="port-majority-"))
print("WORK", work, flush=True)
src = r'''
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def ring(L):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    return G

def cube():
    return nx.Graph((i,i^d) for i in range(8) for d in (1,2,4))

def rotations(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    return {v: tuple(emb.neighbors_cw_order(v)) for v in G}

def rootcodes(rot):
    # A directed root edge and a choice of surface orientation determine all labels.
    keys = {}
    for root in rot:
        best = None
        for first in rot[root]:
            for sign in (-1,1):
                order, labels, pred, code = [root], {root:0}, {root:first}, []
                for v in order:
                    ns = rot[v]
                    j = ns.index(pred[v])
                    for k in range(len(ns)):
                        u = ns[(j+sign*k)%len(ns)]
                        if u not in labels:
                            labels[u] = len(order)
                            order.append(u)
                            pred[u] = v
                        code.append(labels[u])
                    code.append(255)
                key = bytes(code)
                if best is None or key < best:
                    best = key
        keys[root] = best
    return keys

def reps(G):
    codes = rootcodes(rotations(G))
    first = {}
    for v in sorted(G):
        first.setdefault(codes[v],v)
    return list(first.values())

def maximal_masks(G):
    return [sum(1<<v for v in C) for C in nx.find_cliques(nx.complement(G))]

def rational(x):
    return F(float(x)).limit_denominator(10**6)

def scaled(vals):
    den = lcm(*(x.denominator for x in vals))
    return den, [int(x*den) for x in vals]

def solve(G, v, maximal=None):
    if maximal is None:
        maximal = maximal_masks(G)
    verts = sorted(set(G)-{v})
    port = sum(1<<i for i in G[v])
    rows = set()
    for S in maximal:
        S &= ~(1<<v)
        rows.add(S)
        T = S & port
        if T.bit_count() >= 2:
            while T:
                b = T & -T
                rows.add((S & ~port) | b)
                T -= b
    # Every independent set is dominated by one of these rows at the same cost:
    # extend to a parent maximizer under inclusion, then trim ports if necessary.
    rows = sorted(rows)
    masks = np.array(rows, dtype=np.int64)
    A = ((masks[None,:] >> np.array(verts)[:,None]) & 1).astype(np.int8)
    c = np.array([int((s & port).bit_count() >= 2) for s in rows], dtype=np.int8)
    res = linprog(c, A_ub=-A, b_ub=np.full(len(verts),-3/8),
                  A_eq=np.ones((1,len(rows))), b_eq=[1], method="highs-ds")
    if not res.success:
        raise ArithmeticError(res.message)
    ix = np.flatnonzero(res.x > 0)
    D,p = scaled([rational(res.x[i]) for i in ix])
    assert min(p)>=0 and sum(p)==D
    for j in range(len(verts)):
        assert 8*sum(k for k,i in zip(p,ix) if A[j,i]) >= 3*D
    for i in ix:
        S = rows[i]
        assert not (S>>v & 1)
        assert not any((S>>a & 1) and (S>>b & 1) for a,b in G.edges)
    val = F(sum(k for k,i in zip(p,ix) if c[i]),D)
    B,y = scaled([rational(x) for x in -res.ineqlin.marginals] +
                 [rational(res.eqlin.marginals[0])])
    w,t = y[:-1],y[-1]
    assert min(w)>=0
    if sum(w)+abs(t)+B < 2**62:
        assert np.all(np.asarray(w,dtype=np.int64)@A + t <= B*c.astype(np.int64))
    else:
        assert all(t+sum(h for u,h in zip(verts,w) if S>>u & 1) <= B*int(cost)
                   for S,cost in zip(rows,c))
    assert val == F(3*sum(w)+8*t,8*B)
    return val, (D,[(rows[i],k) for i,k in zip(ix,p)]), (B,t,dict(zip(verts,w)))

def strict_certificate(G, v, dual):
    B,t,w = dual
    nodes = sorted(w)
    lab = {a:i for i,a in enumerate(nodes)}
    n = len(nodes)
    edges = [(lab[a],lab[b]) for a,b in G.edges if v not in (a,b)]
    H = nx.Graph()
    H.add_nodes_from(range(2*n))
    H.add_edges_from(edges + [(a+n,b+n) for a,b in edges] +
                     [(lab[a],lab[a]+n) for a in G[v]])
    assert nx.check_planarity(H)[0] and not any(nx.triangles(H).values())
    assert all(H.degree(a)==3 for a in H)
    weights = [w[a] for a in nodes]*2
    adj = [sum(1<<b for b in H[a]) for a in H]
    @lru_cache(None)
    def mwis(S):
        if not S:
            return 0
        a = max((i for i in range(2*n) if S>>i & 1),
                key=lambda i:(adj[i]&S).bit_count())
        R = S ^ (1<<a)
        return max(mwis(R),weights[a]+mwis(R & ~adj[a]))
    alpha = mwis(sum(1<<i for i,x in enumerate(weights) if x))
    assert alpha <= B-2*t and 8*alpha < 3*sum(weights)
    print("STRICT",sorted(H.edges()),weights,alpha,sum(weights),flush=True)
'''
(work/"majority.py").write_text(src)
sys.path.insert(0,str(work))
from majority import *

for name,G in [("cube",cube())]+[(f"ring-{L}",ring(L)) for L in (8,12,16)]:
    M = maximal_masks(G)
    for v in reps(G):
        q,p,d = solve(G,v,M)
        print(name,"delete",v,"ports",sorted(G[v]),"exact minimum",q,
              "primal denominator",p[0],"parent maximal rows",len(M),flush=True)
        if name in ("cube","ring-8"):
            print("primal (row bitmask,multiplicity)",p,
                  "dual (scale,intercept,nonzero weights)",
                  (d[0],d[1],{i:x for i,x in d[2].items() if x}),flush=True)
        if q>F(1,2):
            strict_certificate(G,v,d)
```
