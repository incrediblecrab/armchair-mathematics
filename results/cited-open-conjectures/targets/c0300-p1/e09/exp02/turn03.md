```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, lcm
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

cases = [
    ('MhCKK@?GO`@A@Q?h?', 133),
    ('MhcGGD@@G__HG@___', None),
    ('RUOh?cH@?C_D_?O?_A??H??g??G?Ag', None),
    ('RUOh?cH@?C_D_?O?_A??H??c??G?BG', 385),
    ('UhCGGC@?K?o?@@?A`?G?`C?C?_H??GA?D??@?`?G', 4094),
]

def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def maxsets(G):
    N = len(G)
    adj = [sum(1<<u for u in G[v]) for v in range(N)]
    @cache
    def best(s):
        if not s:
            return (0,0)
        v = max(vertices(s), key=lambda i:(adj[i]&s).bit_count())
        t = s ^ (1<<v)
        return max(best(t)[0],1+best(t & ~adj[v])[0]), v
    def emit(s,chosen):
        if not s:
            yield chosen
            return
        a,v = best(s)
        t = s ^ (1<<v)
        if best(t)[0] == a:
            yield from emit(t,chosen)
        u = t & ~adj[v]
        if best(u)[0]+1 == a:
            yield from emit(u,chosen | (1<<v))
    full = (1<<N)-1
    return best(full)[0],emit(full,0)

def lift(G,mask):
    n = len(G)
    H = nx.empty_graph(2*n)
    uf = nx.utils.UnionFind(range(n))
    k = 0
    for u,v in sorted(tuple(sorted(e)) for e in G.edges()):
        if uf[u] != uf[v]:
            uf.union(u,v)
            s = 0
        else:
            s = (mask>>k)&1
            k += 1
        H.add_edge(u,v+n*s)
        H.add_edge(u+n,v+n*(1-s))
    assert 0 < mask < 1<<k
    return H

def compact_law(G):
    N = len(G)
    alpha,sets = maxsets(G)
    uf = nx.utils.UnionFind(range(N))
    naut = 0
    for perm in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        naut += 1
        for v in range(N):
            uf.union(v,perm[v])
    orbits = sorted(sorted(c) for c in uf.to_sets())
    masks = [sum(1<<v for v in c) for c in orbits]
    sizes = [len(c) for c in orbits]
    counts = Counter()
    reps = {}
    for S in sets:
        h = tuple((S&m).bit_count() for m in masks)
        counts[h] += 1
        reps[h] = min(S,reps.get(h,S))
    profiles = sorted(reps)
    d = [[N*h[i]-alpha*sizes[i] for i in range(len(sizes))] for h in profiles]
    candidates = []
    def add(ids,cs):
        assert len(ids)==len(cs) and min(cs)>0
        assert all(sum(c*d[j][i] for j,c in zip(ids,cs))==0 for i in range(len(sizes)))
        g = gcd(*cs)
        law = sorted((reps[profiles[j]],int(c//g),profiles[j]) for j,c in zip(ids,cs))
        candidates.append((len(law),sum(x[1] for x in law),law))
    rays = {}
    for j,row in enumerate(d):
        g = gcd(*row)
        if g == 0:
            add([j],[1])
        else:
            ray = tuple(x//g for x in row)
            for k,f in rays.get(tuple(-x for x in ray),()):
                add([k,j],[g,f])
            rays.setdefault(ray,[]).append((j,g))
    if not candidates:
        M = np.array([[1]*len(profiles),*zip(*d)],dtype=int)
        b = np.array([1]+[0]*len(sizes))
        rng = np.random.default_rng(20261203)
        for t in range(72):
            costs = (np.array([sum(abs(x) for x in row) for row in d],dtype=float)
                     if t==0 else rng.random(len(profiles)))
            lp = linprog(costs,A_eq=M,b_eq=b,bounds=(0,None),method='highs-ds')
            assert lp.success,lp.message
            ids = [int(i) for i in np.flatnonzero(lp.x>1e-8)]
            sol,pars = sp.Matrix(M[:,ids].tolist()).gauss_jordan_solve(sp.Matrix(b.tolist()))
            assert not pars.rows
            qs = [Fraction(int(x.p),int(x.q)) for x in sol]
            den = lcm(*(x.denominator for x in qs))
            add(ids,[int(den*x) for x in qs])
    _,total,law = min(candidates)
    hits = [sum(c*h[i] for _,c,h in law) for i in range(len(sizes))]
    assert all(Fraction(x,total*m)==Fraction(alpha,N) for x,m in zip(hits,sizes))
    for S,c,h in law:
        assert S.bit_count()==alpha and all(not(S>>u & S>>v & 1) for u,v in G.edges())
    print("order",N,"alpha",alpha,"number of maximum sets",sum(counts.values()),
          "automorphisms",naut,"maximum-set profiles",len(reps),flush=True)
    print("vertex orbits",orbits,flush=True)
    print("law (mask, multiplicity, orbit counts)",law,"total",total,
          "orbit hits",hits,"common marginal",str(Fraction(alpha,N)),flush=True)

bases = [nx.from_graph6_bytes(code.encode()) for code,_ in cases]
assert all(not nx.is_isomorphic(G,H) for i,G in enumerate(bases) for H in bases[:i])
for G,(code,mask) in zip(bases,cases):
    a,_ = maxsets(G)
    assert 8*a < 3*len(G) and nx.is_biconnected(G) and not nx.check_planarity(G)[0]
    assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
    for u,v in list(G.edges()):
        G.remove_edge(u,v)
        assert maxsets(G)[0] == a+1
        G.add_edge(u,v)
    print("audited edge-minimal biconnected base",repr(code),"alpha",a,flush=True)
    if mask is not None:
        compact_law(lift(G,mask))
```
