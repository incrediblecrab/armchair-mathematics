```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Generate plane triangulations by splitting vertices of the octahedron.
# Face triples are oriented; retain both choices of orientation in isomorphism tests.
def rings(n, faces):
    succ = [{} for _ in range(n)]
    for a,b,c in faces:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            assert j not in succ[i]
            succ[i][j] = k
    out = []
    for s in succ:
        row = [min(s)]
        while s[row[-1]] != row[0]:
            row.append(s[row[-1]])
        assert len(row) == len(s)
        out.append(tuple(row))
    return out

def canonical(R):
    d = list(map(len,R))
    flags = []
    key = None
    for A in (R,[r[::-1] for r in R]):
        for v,r in enumerate(A):
            for i,u in enumerate(r):
                z = (d[v],d[u],d[r[(i+1)%len(r)]],d[r[i-1]])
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
            if j-i in (1,k-1):
                continue
            a,b = row[i],row[j]
            yield (base + [(v if i <= t < j else n,row[t],row[(t+1)%k])
                            for t in range(k)] + [(v,n,a),(v,b,n)])

def dual(faces):
    fs = sorted(tuple(sorted(f)) for f in faces)
    sides = {}
    g = nx.Graph()
    g.add_nodes_from(range(len(fs)))
    for i,f in enumerate(fs):
        for e in combinations(f,2):
            if e in sides:
                g.add_edge(i,sides.pop(e))
            else:
                sides[e] = i
    assert not sides and all(d == 3 for _,d in g.degree())
    assert not any(nx.triangles(g).values())
    return g

def rational(z):
    return F(float(z)).limit_denominator(10**6)

# Find a parent law and prove its optimum by independently checking both
# the primal distribution and the nonnegative weight bound on all maximal sets.
def parent_law(g):
    n = len(g)
    sets = sorted(sum(1<<v for v in s) for s in nx.find_cliques(nx.complement(g)))
    X = np.array([[(s>>v)&1 for s in sets] for v in range(n)],dtype=np.int8)
    r = linprog([0]*len(sets)+[-1], A_ub=np.column_stack((-X,np.ones(n))),
                b_ub=np.zeros(n), A_eq=[[1]*len(sets)+[0]], b_eq=[1],
                method="highs-ds")
    assert r.success, r.message
    t = rational(r.x[-1])
    law = [(s,rational(a)) for s,a in zip(sets,r.x[:-1]) if a > 0]
    assert sum(a for s,a in law) == 1 and all(a >= 0 for s,a in law)
    marg = [sum(a for s,a in law if s>>v&1) for v in range(n)]
    assert min(marg) == t
    weights = [(i,rational(-z)) for i,z in enumerate(r.ineqlin.marginals) if z < 0]
    assert sum(w for _,w in weights) == 1 and all(w >= 0 for _,w in weights)
    assert max(sum(w for i,w in weights if s>>i&1) for s in sets) == t
    return t,law,marg,max(s.bit_count() for s in sets)

p = F(3,8)
_,emb = nx.check_planarity(nx.octahedral_graph())
seen = set()
initial = [tuple(emb.traverse_face(u,v,seen)) for u,v in emb.edges if (u,v) not in seen]
level = [initial]
sharp = []
misses = []
for n in range(6,15):
    dist = Counter()
    trials = passed = 0
    worst = F(0)
    for faces in level:
        g = dual(faces)
        t,law,marg,alpha = parent_law(g)
        dist[str(1/t)] += 1
        g6 = nx.to_graph6_bytes(g,header=False).strip().decode()
        if t < p:
            raise AssertionError(("parent below target; inspect exact dual",g6,str(t)))
        per_delete = []
        for d in g:
            ports = sorted(g[d])
            pm = sum(1<<v for v in ports)
            # Restrict to the patch and independently thin vertex v with
            # retention p/marg[v]. This gives EXACTLY p on every patch vertex.
            triple = sum(a for s,a in law if s&pm == pm)*prod(p/marg[v] for v in ports)
            per_delete.append(triple)
            worst = max(worst,triple)
            trials += 1
            if triple <= F(1,4):
                passed += 1  # exact histogram-slice criterion from turn 2
            else:
                misses.append((g6,d,str(triple)))
        if t == p:
            sharp.append((len(g),g6,alpha,Counter(map(str,per_delete))))
    print("order",2*n-4,"parents",len(level),"exact chi_f counts",dict(dist),
          "inherited laws passing",passed,"/",trials,"largest triple",str(worst),flush=True)
    if n < 14:
        nxt = {}
        for faces in level:
            for fs in children(n,faces):
                key = canonical(rings(n+1,fs))
                if key not in nxt:
                    nxt[key] = fs
        level = list(nxt.values())

print("SHARP parents: (order, graph6, alpha, exact triple probabilities by deletion)")
for n,g6,alpha,count in sharp:
    print(n,repr(g6),alpha,dict(count))
print("Inherited-law misses are NOT counterexamples:",len(misses))
for row in misses[:30]:
    print(repr(row))
```
