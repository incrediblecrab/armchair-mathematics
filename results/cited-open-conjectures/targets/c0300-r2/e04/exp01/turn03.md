```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = monotonic()
def edge(u, v):
    return (min(u, v), max(u, v))

def tri(*v):
    return tuple(sorted(v))

# Enumerate spherical triangulations by legal diagonal flips. Keep the faces,
# not just the adjacency lists, so their cubic duals have explicit embeddings.
def triangulations(k):
    root = set(combinations(range(4), 3))
    for v in range(4, k):
        a,b,c = min(root)
        root.remove((a,b,c))
        root.update([tri(a,b,v), tri(b,c,v), tri(c,a,v)])
    todo = deque()
    buckets = defaultdict(list)
    def insert(faces):
        G = nx.Graph()
        G.add_nodes_from(range(k))
        G.add_edges_from(e for f in faces for e in combinations(f, 2))
        sig = {v: tuple(sorted(G.degree(u) for u in G[v])) for v in G}
        key = tuple(sorted(sig.values()))
        nx.set_node_attributes(G, sig, "sig")
        if any(nx.is_isomorphic(G, H, node_match=lambda x,y: x["sig"] == y["sig"])
               for H in buckets[key]):
            return
        buckets[key].append(G)
        todo.append((G,faces))
    insert(frozenset(root))
    result = []
    while todo:
        G, faces = todo.popleft()
        around = defaultdict(list)
        for a,b,c in faces:
            around[a,b].append(c)
            around[a,c].append(b)
            around[b,c].append(a)
        result.append(faces)
        for (u,v), (a,b) in sorted(around.items()):
            if G.has_edge(a,b):
                continue
            insert((faces - {tri(u,v,a), tri(u,v,b)}) | {tri(a,b,u), tri(a,b,v)})
    return result

def dihedral(f):
    return min(g[i:]+g[:i] for g in (f,f[::-1]) for i in range(len(f)))

def dual(faces):
    fs = sorted(faces)
    G = nx.Graph()
    G.add_nodes_from(range(len(fs)))
    around = defaultdict(list)
    for i,f in enumerate(fs):
        for e in combinations(f,2):
            around[e].append(i)
    G.add_edges_from(around.values())
    cycles = []
    for v in sorted(set().union(*fs)):
        boundary = {i for i,f in enumerate(fs) if v in f}
        x = min(boundary)
        walk = [x, min(boundary.intersection(G[x]))]
        while True:
            z, = boundary.intersection(G[walk[-1]]) - {walk[-2]}
            if z == x:
                break
            walk.append(z)
        assert set(walk) == boundary
        cycles.append(dihedral(tuple(walk)))
    assert nx.check_planarity(G)[0] and all(d == 3 for _,d in G.degree())
    return G, cycles

def placements(G, cycles):
    n = len(G)
    triangles = [{edge(i,j),edge(i,k),edge(j,k)} for i,j,k in combinations(G,3)
                 if G.has_edge(i,j) and G.has_edge(i,k) and G.has_edge(j,k)]
    possible = []
    for f in sorted(cycles):
        es = tuple(edge(u,v) for u,v in zip(f,f[1:]+f[:1]))
        if all(not t.isdisjoint(es) for t in triangles):
            possible.append((f,es))
    if not possible:
        return
    aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    for f,es in possible:
        images = [dihedral(tuple(a[v] for v in f)) for a in aut]
        if f != min(images):
            continue
        perms = {tuple(es.index(edge(a[u],a[v])) for u,v in es)
                 for a,image in zip(aut,images) if image == f}
        for ix in combinations_with_replacement(range(len(f)),5):
            if any(tuple(sorted(g[i] for i in ix)) < ix for g in perms):
                continue
            if any(t.isdisjoint(es[i] for i in ix) for t in triangles):
                continue
            H = G.copy()
            H.add_nodes_from(range(n,n+5))
            nxt = n
            for i,m in sorted(Counter(ix).items()):
                u,v = f[i],f[(i+1)%len(f)]
                H.remove_edge(u,v)
                nx.add_path(H,[u,*range(nxt,nxt+m),v])
                nxt += m
            yield H,f,ix

pairs = [(1<<i) | (1<<((i+2)%5)) for i in range(5)]
pent = [0]+[1<<i for i in range(5)]+pairs
cost = [2-max(s.bit_count() for s in pent if not p&s) for p in range(32)]
rings = []
for single,mult in [(False,[2,1,1,2,2]),(True,[1,2,2,1,1])]:
    for j in range(5):
        row = tuple(pairs[(i+j)%5] for i,m in enumerate(mult) for _ in range(m))
        rings.append(row+((1<<j,) if single else ()))

def tickets(H,n,base):
    var = lambda v,t: 1+8*v+t
    edges = list(H.edges())
    clauses = [[-var(u,t),-var(v,t)] for u,v in edges for t in range(8)]
    with Solver(name="g4", bootstrap_with=base+clauses) as solver:
        for ring in rings:
            bans = [-var(n+i,t) for t,m in enumerate(ring) for i in range(5) if m>>i&1]
            solver.conf_budget(3000)
            if solver.solve_limited(assumptions=bans) is not True:
                continue
            yes = set(solver.get_model())
            sets = [sum(1<<v for v in H if var(v,t) in yes) for t in range(8)]
            assert all(not ((s>>u&1) and (s>>v&1)) for s in sets for u,v in edges)
            assert all(sum(s>>v&1 for s in sets)>=3 for v in H)
            assert all(not ((s>>n)&r) and r in pent for s,r in zip(sets,ring))
            assert all(sum(r>>i&1 for r in ring)>=3 for i in range(5))
            return F(sum(cost[s>>n] for s in sets),8), [
                s|(r<<(n+5)) for s,r in zip(sets,ring)]
    return None, []

def independent(G):
    out = [0]
    for v in range(len(G)):
        nb = sum(1<<u for u in G[v] if u<v)
        out += [s|(1<<v) for s in out if not s&nb]
    return out

def exact_lp(H,n):
    S = independent(H)
    closed = [(1<<v)|sum(1<<u for u in H[v]) for v in range(n)]
    cols = [s for s in S if all(s&b for b in closed)]
    A = ((np.asarray(cols,dtype=np.int64)[None,:] >> np.arange(n+5)[:,None])&1).astype(float)
    r = linprog([cost[s>>n] for s in cols],A_ub=-A,b_ub=np.full(n+5,-3/8),
                A_eq=np.ones((1,len(cols))),b_eq=[1],method="highs-ds")
    assert r.success, (r.message,sorted(H.edges()))
    rat = lambda x: F(float(x)).limit_denominator(10**7)
    p = [(s,rat(x)) for s,x in zip(cols,r.x) if x>0]
    assert sum(x for _,x in p)==1 and min(x for _,x in p)>=0
    assert min(sum(x for s,x in p if s>>v&1) for v in H)>=F(3,8)
    opt = sum(x*cost[s>>n] for s,x in p)
    w = list(map(rat,-r.ineqlin.marginals))
    assert min(w)>=0
    D = lcm(*(x.denominator for x in w))
    W = [int(x*D) for x in w]
    nz = [(1<<v,x) for v,x in enumerate(W) if x]
    intercept = min(D*cost[s>>n]-sum(x for b,x in nz if s&b) for s in S)
    assert opt == (intercept+F(3,8)*sum(W))/D
    return opt,p,W+[D]*5

for n,known in [(14,50),(16,233)]:
    T = triangulations(n//2+2)
    assert len(T)==known, (n,len(T))
    print("polyhedral cores generated", n, len(T), flush=True)
    clauses = [[1+8*v+t for t in ts] for v in range(n+5)
               for ts in combinations(range(8),6)]
    hist, joined, shape = Counter(), Counter(), Counter()
    printed = set()
    for idx,faces in enumerate(T):
        G,cycles = dual(faces)
        for H,f,ix in placements(G,cycles):
            bound,tt = tickets(H,n,clauses)
            if bound == 0:
                opt = F(0)
            else:
                opt,p,W = exact_lp(H,n)
                tag = (opt, tuple(sorted(set(w for w in W if w))))
                if opt>0 and (tag not in printed or opt>F(1,8)):
                    J = H.copy()
                    J.add_edges_from((n+i,n+5+i) for i in range(5))
                    nx.add_cycle(J,range(n+5,n+10))
                    assert all(d==3 for _,d in J.degree()) and not nx.number_of_selfloops(J)
                    assert nx.check_planarity(J)[0] and not any(nx.triangles(J).values())
                    S = independent(J)
                    aw,win = max((sum(x for v,x in enumerate(W) if s>>v&1),s) for s in S)
                    gap = 3*sum(W)-8*aw
                    assert gap==8*W[-1]*(opt-F(1,8))
                    print("positive",str(opt),"n",n,"core",sorted(G.edges()),"face",f,
                          "placement",ix,"joined edges",sorted(J.edges()),"numsets",len(S),
                          "alpha",max(s.bit_count() for s in S),"weights",W,"aw",aw,
                          "attains",hex(win),"gap",gap,"patch primal",[(hex(s),str(x)) for s,x in p],
                          "joined tickets",[hex(s) for s in tt],flush=True)
                    printed.add(tag)
                    if gap>0:
                        raise SystemExit("strict counterexample")
            hist[str(opt)]+=1
            shape[len(set(ix)),str(opt)]+=1
            joined["certified" if tt else "not certified"]+=1
            if monotonic()-start>264:
                print("partial",n,"finished cores",idx,"of",len(T),"exact loss",
                      dict(hist),"joined",dict(joined),"by occupied edges",dict(shape),flush=True)
                raise SystemExit
    print("complete",n,"cores",len(T),"exact loss",dict(hist),"joined",dict(joined),
          "by occupied edges",dict(shape),"elapsed",round(monotonic()-start,1),flush=True)
```
