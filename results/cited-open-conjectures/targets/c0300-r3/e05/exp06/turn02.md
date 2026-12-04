```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

def addclass(pool, g):
    if not any(h.number_of_edges() == g.number_of_edges() and nx.is_isomorphic(g,h)
               for h in pool):
        pool.append(g.copy())

def maximal(g):
    return list(nx.find_cliques(nx.complement(g)))

small = []
for h in nx.graph_atlas_g():
    if len(h) != 7 or not nx.is_connected(h) or max(dict(h.degree()).values()) > 3:
        continue
    if any(nx.triangles(h).values()) or max(map(len,maximal(h))) > 3:
        continue
    free = [v for v in h if h.degree(v) < 3]
    for k in (1,2,3):
        for nb in combinations(free,k):
            if any(h.has_edge(x,y) for x,y in combinations(nb,2)):
                continue
            g = h.copy()
            g.add_edges_from((7,v) for v in nb)
            if nx.check_planarity(g)[0] and max(map(len,maximal(g))) == 3:
                addclass(small,g)
print("8-cores:", [(g6(g),g.number_of_edges()) for g in small], flush=True)

large = []
seed = nx.from_graph6_bytes(b'OqMB?KO?G@?A?B?@?AO?B')
addclass(large,seed)
for u in small:
    for v in small:
        h = nx.disjoint_union(u,v)
        for x in h:
            if x >= 8 or h.degree(x) >= 3:
                continue
            for y in range(8,16):
                if h.degree(y) >= 3:
                    continue
                g = h.copy()
                g.add_edge(x,y)
                addclass(large,g)

n = 16
seven = [sum(1<<v for v in s) for s in combinations(range(n),7)
         if all((v+1)%n not in s for v in s)]
chords = [(i,j) for i,j in combinations(range(n),2) if 3 <= j-i <= n-3]
hit = {(i,j):sum(1<<k for k,s in enumerate(seven)
                 if s>>i&1 and s>>j&1) for i,j in chords}
@lru_cache(None)
def possible(free):
    if not free:
        return 0
    bit = free & -free
    i = bit.bit_length()-1
    rest = free ^ bit
    r = possible(rest)
    for j in range(i+1,n):
        if rest>>j&1:
            r |= hit.get((i,j),0)
    return r
dihedral = [tuple((sign*i+offset)%n for i in range(n))
            for offset in range(n) for sign in (-1,1)]
seen = set()
def gen(free, missing, edges):
    if missing & ~possible(free):
        return
    if not free:
        key = min(tuple(sorted(tuple(sorted((f[i],f[j]))) for i,j in edges)) for f in dihedral)
        if key in seen:
            return
        seen.add(key)
        g = nx.cycle_graph(n)
        g.add_edges_from(key)
        if nx.check_planarity(g)[0]:
            addclass(large,g)
        return
    bit = free & -free
    i = bit.bit_length()-1
    rest = free ^ bit
    gen(rest,missing,edges)
    for j in range(i+1,n):
        if rest>>j&1 and (i,j) in hit:
            gen(rest^(1<<j),missing & ~hit[i,j],edges+[(i,j)])
gen((1<<n)-1,(1<<len(seven))-1,[])

k = 0
while k < len(large) and len(large) < 6:
    g = large[k]
    k += 1
    for u,v in combinations([u for u in g if g.degree(u)<3],2):
        if g.has_edge(u,v) or set(g[u]) & set(g[v]):
            continue
        h = g.copy()
        h.add_edge(u,v)
        if nx.check_planarity(h)[0]:
            addclass(large,h)
    for u,v in g.edges:
        h = g.copy()
        h.remove_edge(u,v)
        if nx.is_connected(h) and max(map(len,maximal(h))) == 6:
            addclass(large,h)
large.sort(key=lambda g:(g.number_of_edges(),g6(g)))
print("16-cores recovered:", [(g6(g),g.number_of_edges()) for g in large], flush=True)

def exact_p(g):
    S = maximal(g)
    vtx = list(g)
    a = np.array([[int(v in s) for s in S] for v in vtx])
    lp = linprog(np.ones(len(S)), A_ub=-a, b_ub=-np.ones(len(g)),method="highs-ds")
    assert lp.success
    rat = lambda x: Fraction(float(x)).limit_denominator(10**6)
    x = list(map(rat,lp.x))
    w = list(map(rat,-lp.ineqlin.marginals))
    assert min(x+w)>=0 and sum(x)==sum(w)
    assert all(sum(x[i] for i,s in enumerate(S) if v in s)>=1 for v in vtx)
    assert all(sum(z for v,z in zip(vtx,w) if v in s)<=1 for s in S)
    return 1/sum(x)

def sat_fixed(g, ports, masks, d, b):
    vs = {v:i for i,v in enumerate(g)}
    var = lambda v,c: 1+d*vs[v]+c
    with Solver(name='g4') as sl:
        for v in g:
            for z in combinations(range(d),d-b+1):
                sl.add_clause([var(v,c) for c in z])
        for u,v in g.edges:
            for c in range(d):
                sl.add_clause([-var(u,c),-var(v,c)])
        for v,m in zip(ports,masks):
            for c in range(d):
                sl.add_clause([var(v,c) if m>>c&1 else -var(v,c)])
        if not sl.solve():
            return False
        yes = {k for k in sl.get_model() if k>0}
        sets = {v:sum(1<<c for c in range(d) if var(v,c) in yes) for v in g}
        assert all(m.bit_count()>=b for m in sets.values())
        assert all(not(sets[u]&sets[v]) for u,v in g.edges)
        assert tuple(sets[v] for v in ports)==masks
        return True

for core in small+large:
    assert nx.check_planarity(core)[0] and max(dict(core.degree()).values())<=3
    assert not any(nx.triangles(core).values()) and 8*max(map(len,maximal(core)))==3*len(core)
    aut = list(nx.isomorphism.GraphMatcher(core,core).isomorphisms_iter())
    roots = [r for r in sorted(core) if core.degree(r)==3 and min(f[r] for f in aut)==r]
    summary = []
    for r in roots:
        h=core.copy()
        h.remove_node(r)
        ports=tuple(sorted(core[r]))
        p=exact_p(h)
        summary.append((r,ports,str(p),sat_fixed(h,ports,(7,11,19),8,3)))
    print("punctures (root, ports, exact local min_w, common 8:3 profile):",
          g6(core),summary,flush=True)
```
