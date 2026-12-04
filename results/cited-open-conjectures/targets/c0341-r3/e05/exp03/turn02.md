```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
import networkx as nx
from pysat.solvers import Solver

G = nx.icosahedral_graph()
V = sorted(G)
assert V == list(range(12))
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
F = [f for f in combinations(V,3) if all(e in ei for e in combinations(f,2))]
assert len(E) == 30 and len(F) == 20
tri = [sum(1 << ei[e] for e in combinations(f,2)) for f in F]

# Group by EXACT cap set C. U is the union of sides of C. In this group,
# edges in U have length 2; every other edge can be treated as requiring
# BOTH the length-2 and length-3 inequalities for an upper-bound witness.
# This strengthens feasibility, so a failed group is unresolved, not infeasible.
n = 1 << len(F)
union = np.zeros(n, dtype=np.uint32)
for i,t in enumerate(tri):
    h = 1 << i
    union[h:2*h] = union[:h] | t
ways = np.fromiter((1 << (30-int(u).bit_count()) for u in union),
                   dtype=np.int64, count=n)
for i in range(len(F)):
    h = 1 << i
    a = ways.reshape(-1, 2*h)
    a[:,:h] -= a[:,h:]
assert int(ways.sum()) == 1 << 30 and ways.min() >= 0
pending = set(map(int,union[ways > 0]))
assert len(pending) == np.count_nonzero(ways)
pending.remove(0)
print("uncapped labelings",int(ways[0]),"capped labelings",(1<<30)-int(ways[0]),
      "nonempty realizable cap sets",len(pending),flush=True)

# Edge-mask permutations, using byte lookup tables for the 120 automorphisms.
autos = []
for m in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
    perm = [1 << ei[tuple(sorted((m[u],m[v])))] for u,v in E] + [0,0]
    tab = []
    for pos in (0,8,16,24):
        row = [0]*256
        for b in range(1,256):
            row[b] = row[b & (b-1)] | perm[pos+(b & -b).bit_length()-1]
        tab.append(row)
    autos.append(tab)
assert len(autos) == 120

# First two exact integral laws:
# triangle palette {12,13,23} for a 3-colorable length-3 skeleton;
# star palette {12,13,14,15} with at most two classes on each cap.
S = Solver(name="g3")
def x(v,c): return 1+4*v+c
def gate(i): return 49+i
def cap(j): return 79+j
def one(s, cells):
    s.add_clause(cells)
    for a,b in combinations(cells,2): s.add_clause([-a,-b])
for v in V: one(S,[x(v,c) for c in range(4)])
S.add_clause([x(0,0)])
for i,(u,v) in enumerate(E):
    for c in range(4):
        S.add_clause([-gate(i),-x(u,c),-x(v,c)])
for j,(u,v,w) in enumerate(F):
    for a,b,c in permutations(range(4),3):
        S.add_clause([-cap(j),-x(u,a),-x(v,b),-x(w,c)])

# Complete 2-subset repertoire for a common integral group witness.
P = [sum(1 << a for a in c) for c in combinations(range(5),2)]
Q = [31 ^ p for p in P]
T = Solver(name="g3")
def y(v,c): return 1+10*v+c
def eg(i): return 121+i
def fg(j): return 151+j
def z(j,h): return 171+10*j+h
for v in V: one(T,[y(v,c) for c in range(10)])
T.add_clause([y(0,0)])
for i,(u,v) in enumerate(E):
    for c,p in enumerate(P):
        T.add_clause([-eg(i),-y(u,c),-y(v,c)])
        for d,q in enumerate(P):
            if not (p & q): T.add_clause([-y(u,c),-y(v,d)])
for j,f in enumerate(F):
    T.add_clause([-fg(j)]+[z(j,h) for h in range(10)])
    for h,q in enumerate(Q):
        for v in f:
            for c,p in enumerate(P):
                if p & ~q: T.add_clause([-z(j,h),-y(v,c)])

def read(s,var,palette):
    pos = set(a for a in s.get_model() if a > 0)
    return [next(p for c,p in enumerate(palette) if var(v,c) in pos) for v in V]

stats = Counter()
examples = {}
hard = []
while pending:
    u = pending.pop()
    b0,b1,b2,b3 = ((u >> j) & 255 for j in (0,8,16,24))
    orbit = {a[b0]|b[b1]|c[b2]|d[b3] for a,b,c,d in autos}
    assert (orbit-{u}) <= pending
    pending.difference_update(orbit)
    cs = [j for j,t in enumerate(tri) if u & t == t]
    cm = sum(1 << j for j in cs)
    assert int(union[cm]) == u and ways[cm] > 0
    outside = [i for i in range(30) if not (u >> i & 1)]
    gs = [gate(i) for i in outside]
    law = None
    if S.solve(assumptions=gs+[-x(v,3) for v in V]):
        typ = "3-class"
        law = read(S,x,[3,5,6])
    elif S.solve(assumptions=gs+[cap(j) for j in cs]):
        typ = "4-star"
        law = read(S,x,[3,5,9,17])
    elif T.solve(assumptions=[eg(i) for i in outside]+[fg(j) for j in cs]):
        typ = "general integral"
        law = read(T,y,P)
    else:
        typ = "unresolved"
        hard.append((u,cm,len(orbit),int(ways[cm])))
    if law is not None:
        assert all(p.bit_count()==2 and 0 <= p < 32 for p in law)
        for i,(v,w) in enumerate(E):
            r = (law[v]&law[w]).bit_count()
            assert r >= 1 and (u >> i & 1 or r == 1)
        assert all((law[a]|law[b]|law[c]).bit_count() <= 3
                   for j in cs for a,b,c in [F[j]])
        if typ not in examples or len(cs)>len(examples[typ][1]):
            examples[typ] = (u,cs,law)
    stats[typ,"orbits"] += 1
    stats[typ,"cap sets"] += len(orbit)
    stats[typ,"labelings"] += len(orbit)*int(ways[cm])
assert sum(v for (k,t),v in stats.items() if t=="labelings")+int(ways[0]) == 1<<30
print("exact group counts",dict(sorted(stats.items())))
print("examples (length-2 union edge mask, capped face indices, terminal color masks)",examples)
print("unresolved orbits",len(hard),"first 20",sorted(hard)[:20])
```
