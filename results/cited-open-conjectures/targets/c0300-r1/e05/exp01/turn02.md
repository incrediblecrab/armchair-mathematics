```python
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

deadline = time.monotonic() + 255
Ts = [()] + [(i,) for i in range(5)] + [(i,(i+2)%5) for i in range(5)]

# Enumerate spherical triangulations by undoing edge contractions. Their duals
# test the cubic, 3-connected case, where equality is not forced by block B.
tetra = ((1,2,3),(0,3,2),(0,1,3),(0,2,1))

def canon(R, marked=None):
    n = len(R)
    deg = list(map(len,R))
    roots = range(n) if marked is None else [marked]
    sig = {v:(deg[v],tuple(sorted(deg[x] for x in R[v]))) for v in roots}
    largest = max(sig.values())
    best = None
    for v in roots:
        if sig[v] != largest:
            continue
        nd = max(deg[x] for x in R[v])
        for a in R[v]:
            if deg[a] != nd:
                continue
            for sign in (1,-1):
                ids = [-1]*n
                ids[v] = 0
                queue = [(v,a)]
                code = bytearray()
                for x,parent in queue:
                    cyc = R[x]
                    j = cyc.index(parent)
                    code.append(len(cyc))
                    for k in range(len(cyc)):
                        y = cyc[(j+sign*k)%len(cyc)]
                        if ids[y] == -1:
                            ids[y] = len(queue)
                            queue.append((y,x))
                        code.append(ids[y])
                assert len(queue) == n
                if best is None or code < best:
                    best = code
    return bytes(best)

def split(R,v,i,j):
    t = len(R)
    C = R[v]
    a,b = C[i],C[j]
    mid = C[i+1:j]
    D = list(R)
    D[v] = (a,t,b) + C[j+1:] + C[:i]
    D.append((a,) + mid + (b,v))
    for x in mid:
        D[x] = tuple(t if y==v else y for y in R[x])
    k = R[a].index(v)
    D[a] = R[a][:k] + (t,) + R[a][k:]
    k = R[b].index(v)+1
    D[b] = R[b][:k] + (t,) + R[b][k:]
    return tuple(D)

def next_level(level, final=False):
    found = {}
    for R in level:
        if time.monotonic() > deadline:
            raise TimeoutError
        low = {x for x in range(len(R)) if len(R[x]) == 3}
        if final and len(low) > 2:
            continue
        for v,C in enumerate(R):
            d = len(C)
            for i,j in combinations(range(d),2):
                if final and (j-i in (1,d-1) or not low <= {C[i],C[j]}):
                    continue
                D = split(R,v,i,j)
                key = canon(D)
                if key not in found:
                    found[key] = D
    return list(found.values())

def dual(R):
    faces = sorted({tuple(sorted((v,a,C[(i+1)%len(C)])))
                    for v,C in enumerate(R) for i,a in enumerate(C)})
    assert len(faces) == 2*len(R)-4
    idx = {f:i for i,f in enumerate(faces)}
    sides = {}
    G = nx.empty_graph(len(faces))
    for i,f in enumerate(faces):
        for e in combinations(f,2):
            if e in sides:
                G.add_edge(i,sides.pop(e))
            else:
                sides[e] = i
    assert not sides and all(k == 3 for _,k in G.degree())
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    marked = set()
    for z,C in enumerate(R):
        if len(C) != 5:
            continue
        cap = tuple(idx[tuple(sorted((z,C[i],C[(i+1)%5])))] for i in range(5))
        p = tuple(next(iter(set(G[x])-set(cap))) for x in cap)
        if len(set(p)) < 5:
            continue
        key = canon(R,z)
        if key not in marked:
            marked.add(key)
            yield G,cap,p

def integer_ray(xs):
    fs = [Fraction(float(x)).limit_denominator(100000) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    a = [int(x*d) for x in fs]
    g = gcd(*a)
    assert g and min(a) >= 0
    return [x//g for x in a]

def optimum(G):
    verts = sorted(G)
    masks = sorted(sum(1<<v for v in I) for I in nx.find_cliques(nx.complement(G)))
    M = np.array([[(m>>v)&1 for v in verts] for m in masks],dtype=float)
    sol = linprog(-np.ones(len(verts)),A_ub=M,b_ub=np.ones(len(masks)),method="highs-ds")
    assert sol.success,sol.message
    w = dict(zip(verts,integer_ray(sol.x)))
    coeff = integer_ray(-sol.ineqlin.marginals)
    law = [(m,k) for m,k in zip(masks,coeff) if k]
    for m,k in law:
        assert all(not ((m>>a)&(m>>b)&1) for a,b in G.edges())
    hits = [sum(k for m,k in law if m>>v&1) for v in verts]
    den = sum(k for m,k in law)
    W = sum(w.values())
    A = max(sum(w[v] for v in verts if m>>v&1) for m in masks)
    assert W*min(hits) == A*den
    return Fraction(W,A),w,W,A,law,den,min(hits),max(m.bit_count() for m in masks)

def branch_values(H,cap,p,w):
    full = sum(1<<x for x in H)
    adj = {x:sum(1<<y for y in H[x]) for x in H}
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s & -s
        x = b.bit_length()-1
        return max(mw(s^b),w[x]+mw((s^b)&~adj[x]))
    return [sum(w[cap[i]] for i in T)+mw(full ^ sum(1<<p[i] for i in T)) for T in Ts]

level = [tetra]
best_key = None
partial = Counter()
try:
    for m in range(5,14):
        level = next_level(level,final=(m==13))
        print("dual order",m,"triangulations",len(level),
              "(min degree >=4 only)" if m==13 else "(unrestricted)",flush=True)
        known = {5:1,6:2,7:5,8:14,9:50,10:233,11:1249,12:7595}
        if m in known:
            assert len(level) == known[m]
        if m < 10:
            continue
        partial = Counter()
        graphs = 0
        for R in level:
            if time.monotonic() > deadline:
                raise TimeoutError
            if min(map(len,R)) < 4 or 5 not in map(len,R):
                continue
            ans = None
            for G,cap,p in dual(R):
                if ans is None:
                    ans = optimum(G)
                    graphs += 1
                q,w,W,A,law,den,hits,alpha = ans
                H = G.subgraph(set(G)-set(cap)).copy()
                assert nx.is_connected(H)
                branches = branch_values(H,cap,p,w)
                assert max(branches) == A
                if 8*A < 3*W:
                    print("STRICT",sorted(G.edges()),"cap",cap,"ports",p,
                          "weights",w,"branches",branches,"W",W,flush=True)
                    raise SystemExit
                qH = optimum(H)[0]
                partial[(str(qH),str(q))] += 1
                key = (q,q-qH,-den)
                if best_key is None or key > best_key:
                    best_key = key
                    print("BENCHMARK",dict(H=sorted(tuple(sorted(e)) for e in H.edges()),
                          cap=cap,ports=p,qH=str(qH),qG=str(q),alpha=alpha,
                          w=[w[i] for i in range(len(G))],W=W,A=A,
                          branches=branches,law=law,den=den,min_hits=hits),flush=True)
        print("COMPLETE patch order",2*m-9,"unmarked graphs",graphs,
              "marked cap orbits (chi_f(H),chi_f(G))",dict(partial),flush=True)
        partial = Counter()
except TimeoutError:
    print("unfinished level; additional certified cap orbits",dict(partial),flush=True)
```
