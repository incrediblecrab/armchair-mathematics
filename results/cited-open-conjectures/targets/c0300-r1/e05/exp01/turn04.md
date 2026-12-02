```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
import time

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

deadline = time.monotonic() + 255
# Start with the 11-vertex patch where capping raises chi_f from 5/2 to
# 8/3. Subdivide arbitrary PATCH edges, never changing the cap or spokes.
E = [(0,1),(0,4),(0,6),(1,2),(1,8),(2,3),(2,10),
     (3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10)]
ports = (3,5,7,9,10)
cap = tuple(range(11,16))
Ts = [()] + [(i,) for i in range(5)] + [(i,(i+2)%5) for i in range(5)]
G0 = nx.Graph(E)
G0.add_edges_from((cap[i],cap[(i+1)%5]) for i in range(5))
G0.add_edges_from(zip(ports,cap))
assert nx.check_planarity(G0)[0] and not any(nx.triangles(G0).values())
for v in G0:
    G0.nodes[v]["cap"] = v in cap
autos = nx.isomorphism.GraphMatcher(
    G0,G0,node_match=lambda a,b:a["cap"]==b["cap"]).isomorphisms_iter()
perms = sorted({tuple(E.index(tuple(sorted((f[a],f[b])))) for a,b in E)
                for f in autos})
seen = set()
reps = []
for m in range(1<<len(E)):
    if m in seen:
        continue
    orbit = {sum(1<<perm[j] for j in range(len(E)) if m>>j&1) for perm in perms}
    seen.update(orbit)
    reps.append((m,len(orbit)))
assert len(seen) == 1<<len(E)
print("marked edge group",len(perms),"parity orbits",len(reps),flush=True)

# A (5:2) law is an exact optimum when it exists: each vertex occurs
# twice in five rows, and unit weight on the intact pentagon gives W/A=5/2.
# Row i on the pentagon is the independent pair {i,i+2}.
def x(v,c):
    return 1+5*v+c

sel = [56+j for j in range(len(E))]
def shared(j,c):
    return 56+len(E)+5*j+c

cnf = []
for v in range(11):
    row = [x(v,c) for c in range(5)]
    cnf.extend([-u for u in triple] for triple in combinations(row,3))
    cnf.extend(list(four) for four in combinations(row,4))
for i,v in enumerate(ports):
    for c in (i,(i-2)%5):
        cnf.append([-x(v,c)])
for j,(a,b) in enumerate(E):
    for c in range(5):
        cnf.extend(([sel[j],-x(a,c),-x(b,c)],
                    [-shared(j,c),x(a,c)],[-shared(j,c),x(b,c)]))
    cnf.append([-sel[j]]+[shared(j,c) for c in range(5)])

def graph(m):
    g = G0.copy()
    for j,(a,b) in enumerate(E):
        if m>>j&1:
            v = 16+j
            g.remove_edge(a,b)
            g.add_edges_from([(a,v),(v,b)])
    return g

def five_cert(m,model):
    pos = set(z for z in model if z>0)
    colors = {v:sum(1<<c for c in range(5) if x(v,c) in pos) for v in range(11)}
    for i,v in enumerate(cap):
        colors[v] = (1<<i)|(1<<((i-2)%5))
    for j,(a,b) in enumerate(E):
        if m>>j&1:
            available = 31 & ~(colors[a]|colors[b])
            two = [1<<i for i in range(5) if available>>i&1][:2]
            assert len(two)==2
            colors[16+j] = sum(two)
            assert not (colors[a]&colors[16+j] or colors[b]&colors[16+j])
        else:
            assert not colors[a]&colors[b]
    assert all(c.bit_count()==2 for c in colors.values())
    assert all(not colors[a]&colors[b] for a,b in G0.edges() if a in cap or b in cap)

def int_ray(xs):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in xs]
    d = lcm(*(f.denominator for f in fs))
    z = [int(f*d) for f in fs]
    k = gcd(*z)
    assert k and min(z)>=0
    return [t//k for t in z]

def exact(g):
    vs = sorted(g)
    sets = sorted(sum(1<<v for v in s) for s in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>v)&1 for v in vs] for m in sets],dtype=float)
    sol = linprog(-np.ones(len(vs)),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert sol.success,sol.message
    w = dict(zip(vs,int_ray(sol.x)))
    coeff = int_ray(-sol.ineqlin.marginals)
    law = [(m,k) for m,k in zip(sets,coeff) if k]
    for m,k in law:
        assert all(not ((m>>a)&(m>>b)&1) for a,b in g.edges())
    hits = min(sum(k for m,k in law if m>>v&1) for v in vs)
    den = sum(k for m,k in law)
    W = sum(w.values())
    A = max(sum(w[v] for v in vs if m>>v&1) for m in sets)
    assert den*A == W*hits
    return Fraction(W,A),w,W,A,law,max(m.bit_count() for m in sets)

def branches(g,w):
    h = g.subgraph(set(g)-set(cap))
    adj = {v:sum(1<<u for u in h[v]) for v in h}
    full = sum(1<<v for v in h)
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s&-s
        v = b.bit_length()-1
        return max(mw(s^b),w[v]+mw((s^b)&~adj[v]))
    return [sum(w[cap[i]] for i in t)+mw(full^sum(1<<ports[i] for i in t)) for t in Ts]

hist, labelled, by_k = Counter(), Counter(), Counter()
pending = []
# Finish the cheap exact tests for the entire family before solving larger LPs.
with Solver(name="g4",bootstrap_with=cnf) as sat:
    for m,size in reps:
        if time.monotonic()>deadline:
            raise TimeoutError("SAT phase")
        if sat.solve(assumptions=[s if m>>j&1 else -s for j,s in enumerate(sel)]):
            five_cert(m,sat.get_model())
            hist["5/2"] += 1
            labelled["5/2"] += size
            by_k[(m.bit_count(),"5/2")] += 1
        else:
            pending.append((m,size))
print("exact at 5/2 via five rows",dict(hist),"requiring LP",len(pending),flush=True)

best = None
done = 0
for m,size in sorted(pending,key=lambda r:(r[0].bit_count(),r[0])):
    if time.monotonic()>deadline:
        break
    g = graph(m)
    q,w,W,A,law,alpha = exact(g)
    br = branches(g,w)
    assert max(br)==A
    hist[str(q)] += 1
    labelled[str(q)] += size
    by_k[(m.bit_count(),str(q))] += 1
    done += 1
    if 8*A < 3*W:
        print("STRICT",dict(edges=sorted(g.edges()),cap=cap,ports=ports,w=w,
                            W=W,A=A,branches=br),flush=True)
        break
    if m and q>Fraction(5,2):
        key = (q,Fraction(len(g),alpha)<q,m.bit_count())
        if best is None or key>best:
            best = key
            qH = exact(g.subgraph(set(g)-set(cap)).copy())[0]
            print("BENCHMARK",dict(subdivided=[e for j,e in enumerate(E) if m>>j&1],
                  new_vertex_rule="16+zero-based edge index",qH=str(qH),qG=str(q),
                  alpha=alpha,w=w,W=W,A=A,branches=br,law=law),flush=True)
print("completed LPs",done,"of",len(pending),"orbit histogram",dict(hist),
      "labelled histogram",dict(labelled),flush=True)
print("orbits strictly above 5/2 by (#subdivisions,chi_f)",
      sorted((k,v) for k,v in by_k.items() if k[1]!="5/2"),flush=True)
if done==len(pending) and all(Fraction(q)<=Fraction(8,3) for q in hist):
    print("ALL LENGTHS certified: each odd path folds onto one edge and each "
          "even path onto a two-edge path, fixing endpoints and the entire cap.")
```
