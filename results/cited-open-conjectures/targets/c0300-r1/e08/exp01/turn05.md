```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import lcm, prod
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Regenerate the same parents and revisit every inherited-law miss.
def rings(n, faces):
    succ = [{} for _ in range(n)]
    for a,b,c in faces:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            succ[i][j] = k
    rows = []
    for s in succ:
        row = [min(s)]
        while s[row[-1]] != row[0]:
            row.append(s[row[-1]])
        assert len(row) == len(s)
        rows.append(tuple(row))
    return rows

def canonical(R):
    degrees = list(map(len,R))
    flags = []
    key = None
    for A in (R,[r[::-1] for r in R]):
        for v,r in enumerate(A):
            for i,u in enumerate(r):
                z = (degrees[v],degrees[u],degrees[r[(i+1)%len(r)]],degrees[r[i-1]])
                if key is None or z < key:
                    key,flags = z,[]
                if z == key:
                    flags.append((A,v,u))
    def code(A,v,u):
        ids = {v:0}
        queue = [(v,u)]
        out = []
        for v,parent in queue:
            row = A[v]
            i = row.index(parent)
            out.append(len(row))
            for w in row[i:]+row[:i]:
                if w not in ids:
                    ids[w] = len(ids)
                    queue.append((w,v))
                out.append(ids[w])
        return bytes(out)
    return min(code(*f) for f in flags)

def children(n,faces):
    for v,row in enumerate(rings(n,faces)):
        base = [f for f in faces if v not in f]
        k = len(row)
        for i,j in combinations(range(k),2):
            if j-i not in (1,k-1):
                yield base + [(v if i<=t<j else n,row[t],row[(t+1)%k])
                              for t in range(k)] + [(v,n,row[i]),(v,row[j],n)]

def dual(faces):
    fs = sorted(tuple(sorted(f)) for f in faces)
    sides = {}
    g = nx.empty_graph(len(fs))
    for i,f in enumerate(fs):
        for e in combinations(f,2):
            if e in sides:
                g.add_edge(i,sides.pop(e))
            else:
                sides[e] = i
    assert not sides and all(d==3 for _,d in g.degree())
    return g

def maximal_sets(g):
    return sorted(sum(1<<v for v in s) for s in nx.find_cliques(nx.complement(g)))

def matrix(V,sets):
    return np.array([[(s>>v)&1 for s in sets] for v in V],dtype=np.int8)

def rat(z):
    return F(float(z)).limit_denominator(10**7)

def certificate(sets,values,V):
    law = [(s,rat(z)) for s,z in zip(sets,values) if z>1e-12]
    assert sum(a for s,a in law)==1 and min(a for s,a in law)>0
    marg = {v:sum(a for s,a in law if s>>v&1) for v in V}
    assert min(marg.values())>=F(3,8)
    return law,marg

def patch_minimum(g,d):
    V = sorted(set(g)-{d})
    ports = sorted(g[d])
    pm = sum(1<<v for v in ports)
    patch = g.subgraph(V)
    # Any set avoiding 111 extends inside patch minus an omitted port.
    # Any set containing 111 extends to a maximal set of the patch.
    sets0 = sorted(set().union(*(maximal_sets(patch.subgraph(set(V)-{v})) for v in ports)))
    assert all(s&pm != pm for s in sets0)
    X = matrix(V,sets0)
    k = len(sets0)
    r = linprog(np.zeros(k),A_ub=-X,b_ub=np.full(len(V),-3/8),
                A_eq=np.ones((1,k)),b_eq=[1],method="highs-ds")
    if r.success:
        law,_ = certificate(sets0,r.x,V)
        return F(0),law,None
    assert r.status==2,r.message
    sets = sets0 + [s for s in maximal_sets(patch) if s&pm==pm]
    X = matrix(V,sets)
    costs = [int(s&pm==pm) for s in sets]
    r = linprog(costs,A_ub=-X,b_ub=np.full(len(V),-3/8),
                A_eq=np.ones((1,len(sets))),b_eq=[1],method="highs-ds")
    assert r.success,r.message
    law,_ = certificate(sets,r.x,V)
    opt = sum(a for s,a in law if s&pm==pm)
    w = {v:rat(-z) for v,z in zip(V,r.ineqlin.marginals)}
    assert min(w.values())>=0
    b = min(c-sum(z for v,z in w.items() if s>>v&1) for s,c in zip(sets,costs))
    assert opt==F(3,8)*sum(w.values())+b
    return opt,law,w

def strict_global_witness(g,d,w):
    from itertools import product
    V = sorted(set(g)-{d})
    ports = sorted(g[d])
    D = lcm(*(z.denominator for z in w.values()))
    weights = {v:int(D*z) for v,z in w.items() if z}
    best = []
    for m in range(8):
        chosen = {v for i,v in enumerate(ports) if m>>i&1}
        free = set(V)-set(ports)-set().union(*(set(g[v]) for v in chosen))
        tails = maximal_sets(g.subgraph(free)) if free else [0]
        base = sum(weights.get(v,0) for v in chosen)
        best.append(base+max(sum(z for v,z in weights.items() if s>>v&1) for s in tails))
    seams = [(i,j,1<<((i^j)-1)) for i,j in combinations(range(4),2)]
    Q = [q for q in product(range(8),repeat=4)
         if all(not(q[i]&q[j]&k) for i,j,k in seams)]
    A = max(sum(best[m] for m in q) for q in Q)
    W = 4*sum(weights.values())
    assert 8*A<3*W
    print("STRICT: parent graph6",repr(nx.to_graph6_bytes(g,header=False).strip().decode()),
          "delete",d,"sorted ports",ports,"integer weights per copy",weights,
          "per-mask weighted maxima",best,"global A,W",A,W,flush=True)

p = F(3,8)
_,emb = nx.check_planarity(nx.octahedral_graph())
seen = set()
level = [[tuple(emb.traverse_face(u,v,seen)) for u,v in emb.edges if (u,v) not in seen]]
tot = Counter()
repaired = Counter()
example = None
for n in range(6,15):
    stat = Counter()
    optima = Counter()
    for faces in level:
        g = dual(faces)
        V = sorted(g)
        sets = maximal_sets(g)
        X = matrix(V,sets)
        r = linprog([0]*len(sets)+[-1],A_ub=np.column_stack((-X,np.ones(len(V)))),
                    b_ub=np.zeros(len(V)),A_eq=[[1]*len(sets)+[0]],b_eq=[1],
                    method="highs-ds")
        assert r.success,r.message
        law,marg = certificate(sets,r.x[:-1],V)
        for d in V:
            ports = sorted(g[d])
            pm = sum(1<<v for v in ports)
            raw = sum(a for s,a in law if s&pm==pm)*prod(p/marg[v] for v in ports)
            stat["deletions"] += 1
            if raw <= F(1,4):
                stat["inherited"] += 1
                continue
            z,patchlaw,w = patch_minimum(g,d)
            optima[str(z)] += 1
            if z > F(1,4):
                strict_global_witness(g,d,w)
                raise SystemExit
            stat["repaired"] += 1
            g6 = nx.to_graph6_bytes(g,header=False).strip().decode()
            rank = (raw,z,-len(patchlaw),-len(g))
            if example is None or rank>example[0]:
                example = rank,(g6,d,ports,str(raw),str(z),[(s,str(a)) for s,a in patchlaw])
    print("order",2*n-4,"parents",len(level),dict(stat),
          "exact min triple among misses",dict(optima),flush=True)
    tot.update(stat)
    repaired.update(optima)
    if n<14:
        nxt = {}
        for faces in level:
            for fs in children(n,faces):
                key = canonical(rings(n+1,fs))
                if key not in nxt:
                    nxt[key] = fs
        level = list(nxt.values())
print("TOTAL",dict(tot),"repaired minima",dict(repaired))
print("repair example: parent graph6, deletion, ports, old triple, minimum, patch law",
      repr(example[1]) if example else None)
```
