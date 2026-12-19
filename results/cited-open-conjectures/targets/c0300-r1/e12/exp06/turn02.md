```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

C = nx.cycle_graph(5)
for path in [(4,5,6,0),(6,7,8,1),(8,9,10,2),(11,12,13,14,15,11)]:
    nx.add_path(C,path)
C.add_edges_from(zip(range(11,16),(3,5,7,9,10)))
R = nx.Graph()
for k in (1,7):
    a,b,u,v,c,d = range(k,k+6)
    R.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,v)])
L = nx.cycle_graph(5)
L.add_edges_from([(0,5),(1,6)])
G = [C.subgraph(set(C)-{11}), C.subgraph(set(C)-{0}), R, L]
P = [(3,12,15),(1,4,6),(0,3,9),(5,6,3)]
D = tuple(sum(1<<j for j in c) for c in combinations(range(5),2))
P3 = list(permutations(range(3)))
trans = [{a:sum(1<<p[j] for j in range(5) if a>>j&1) for a in D}
         for p in permutations(range(5))]
orb, canon, lift = {}, {}, {}
for t in product(D,repeat=3):
    if t in canon:
        continue
    orbit = {}
    for h in trans:
        orbit[tuple(h[a] for a in t)] = h
    r = min(orbit)
    # Construct every orbit element from its canonical representative.
    orb[r] = tuple(sorted(orbit))
    for h in trans:
        z = tuple(h[a] for a in r)
        canon[z], lift[z] = r,h
assert len(canon)==1000

def local(g,ports):
    verts = sorted(g)
    def x(v,j): return 1+5*v+j
    clauses = []
    for v in verts:
        b = [x(v,j) for j in range(5)]
        clauses.extend(list(c) for c in combinations(b,4))
        clauses.extend([-i for i in c] for c in combinations(b,3))
    for u,v in g.edges:
        clauses.extend([[-x(u,j),-x(v,j)] for j in range(5)])
    models = {}
    with Solver(name='g3', bootstrap_with=clauses) as sol:
        for t in sorted(orb):
            fixed = [x(v,j) for v,a in zip(ports,t) for j in range(5) if a>>j&1]
            if sol.solve(assumptions=fixed):
                pos = set(sol.get_model())
                m = {v:sum(1<<j for j in range(5) if x(v,j) in pos) for v in verts}
                assert tuple(m[v] for v in ports)==t and all(m[v] in D for v in verts)
                assert all(not(m[u]&m[v]) for u,v in g.edges)
                models[t] = m
    return models

models = [local(g,p) for g,p in zip(G,P)]
domains = [[tuple(sorted({canon[tuple(t[k] for k in perm)] for t in ms}))
            for perm in P3] for ms in models]
print("Feasible ordered port-triple orbits, then distinct permuted domains:",
      [len(m) for m in models], [len(set(ds)) for ds in domains], flush=True)

@cache
def triples(dom):
    return tuple(t for r in dom for t in orb[r])
@cache
def options(dom,forbid):
    return tuple(t for t in triples(dom) if all(not(a&b) for a,b in zip(t,forbid)))
@cache
def last_options(dom,a,b):
    return tuple({t[2]:t for t in options(dom,(a,b))}.values())
@cache
def finish(dom,a,b,c):
    return next((t for t in triples(dom) if not(t[0]&a or t[1]&b or t[2]&c)),None)
@cache
def join(d0,d1,d2,d3):
    for a in d0:  # Fix the global color permutation on patch zero.
        for b in options(d1,(a[0],)):
            for c in last_options(d2,a[1],b[1]):
                d = finish(d3,a[2],b[2],c[2])
                if d is not None:
                    return a,b,c,d

def full_model(i,perm,t):
    native = tuple(t[perm.index(k)] for k in range(3))
    h = lift[native]
    return {v:h[a] for v,a in models[i][canon[native]].items()}

edges = list(combinations(range(4),2))
nbr = [[j for j in range(4) if j!=i] for i in range(4)]
def check(idx,ts):
    perms = [P3[k] for k in idx]
    mm = [full_model(i,p,t) for i,(p,t) in enumerate(zip(perms,ts))]
    for g,m in zip(G,mm):
        assert all(m[v].bit_count()==2 for v in g)
        assert all(not(m[v]&m[w]) for v,w in g.edges)
    for i,j in edges:
        u,v = P[i][perms[i][nbr[i].index(j)]], P[j][perms[j][nbr[j].index(i)]]
        assert not(mm[i][u]&mm[j][v])
    return mm

B = []
for g,ports in zip(G,P):
    vals = [-1]*8
    sets = [0]
    for v in sorted(g):
        adj = sum(1<<w for w in g[v])
        sets += [s | (1<<v) for s in sets if not s&adj]
    for s in sets:
        m = sum(((s>>v)&1)<<k for k,v in enumerate(ports))
        vals[m] = max(vals[m],s.bit_count())
    B.append(vals)
print("Local mask-conditioned unit optima:",B)
T = []
for state in product(range(3),repeat=6):
    t = [0]*4
    for (i,j),s in zip(edges,state):
        if s==1: t[i] |= 1<<nbr[i].index(j)
        if s==2: t[j] |= 1<<nbr[j].index(i)
    T.append(t)
BP = [[[B[i][sum(((m>>j)&1)<<k for j,k in enumerate(perm))] for m in range(8)]
       for perm in P3] for i in range(4)]
miss, hist, sample = [], Counter(), None
for idx in product(range(6),repeat=4):
    a,b,c,d = (BP[i][k] for i,k in enumerate(idx))
    alpha = max(a[i]+b[j]+c[k]+d[l] for i,j,k,l in T)
    ts = join(*(domains[i][k] for i,k in enumerate(idx)))
    if ts is None:
        miss.append(idx)
    else:
        mm = check(idx,ts)
        if sample is None:
            sample = (idx,[ [m[v] for v in sorted(m)] for m in mm])
    hist[alpha,ts is not None] += 1
print("Counts (alpha, admits five equally likely rows covering every vertex twice):",
      sorted(hist.items()))
print("First explicit certificate (permutation indices, vertex color masks):",sample)
print("Five-row misses:",len(miss),"first 12:",miss[:12])
```
