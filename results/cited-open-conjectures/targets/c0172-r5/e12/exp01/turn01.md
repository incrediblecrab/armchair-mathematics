```python
import itertools, json, os, tempfile, time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

work = tempfile.mkdtemp(prefix="triangle_attachment_", dir=".")
print("workspace", work, flush=True)
B = (0, 12, 11, 5, 15, 16)
rim = (0, 1, 2, 3, 4, 10, 9, 8, 7, 6, 5, 11, 12)
G = nx.Graph()
for side, deleted in enumerate(({1, 4, 9, 12}, {9})):
    def f(v):
        return v + 4 if side and v >= 10 else v
    for i, v in enumerate(rim):
        prev, nxt = rim[i-1], rim[(i+1) % len(rim)]
        G.add_edge(f(v), f(nxt))
        if v in deleted:
            G.add_edge(f(prev), f(nxt))
        else:
            G.add_edge(f(v), f(13))
for v in (4, 10, 9, 14):
    G.add_edge(v, 18)
for tip, face in enumerate(((3,4,10), (3,10,13), (0,16,17),
                            (5,15,17), (8,9,14), (8,14,17)), 19):
    assert all(G.has_edge(u,v) for u,v in itertools.combinations(face,2))
    G.add_edges_from((tip,v) for v in face)
assert (len(G), G.number_of_edges()) == (25,66)
aug = G.copy()
aug.add_edges_from((25,v) for v in B)
ok, emb = nx.check_planarity(aug)
assert ok
seen = set()
faces = [emb.traverse_face(u,v,seen) for u in emb for v in emb[u] if (u,v) not in seen]
assert all(len(p)==3 for p in faces)
assert {frozenset(p)-{25} for p in faces if 25 in p} == {
    frozenset((B[i-1], B[i])) for i in range(len(B))}
print("bounded triangles", sum(25 not in p for p in faces),
      "boundary degrees", [G.degree(v) for v in B], flush=True)
with open(os.path.join(work,"graph.json"),"w") as out:
    json.dump(dict(boundary=B, edges=sorted(G.edges())),out)

# Enforce exactly one own color. Off-boundary, for every (demand-1)-set
# of colors there must be a neighbor outside that set. No properness clauses.
C = range(4)
x = lambda v,c: 1 + 4*v + c
clauses = []
for v in range(25):
    clauses.append([x(v,c) for c in C])
    clauses.extend([-x(v,a),-x(v,b)] for a,b in itertools.combinations(C,2))
    if v not in B:
        for small in itertools.combinations(C,min(3,G.degree(v))-1):
            clauses.append([x(u,c) for u in G[v] for c in C if c not in small])

# The four reported mask bits are exactly (neighborhood contains color c)
# OR (neighborhood has >=3 colors). Thus 15 denotes saturation.
fresh = itertools.count(101).__next__
maskvars = []
for v in B:
    ys = [fresh() for c in C]
    sat = fresh()
    zs = [fresh() for c in C]
    maskvars.append(zs)
    for c,y in enumerate(ys):
        ns = [x(u,c) for u in G[v]]
        clauses.append([-y]+ns)
        clauses.extend([-n,y] for n in ns)
        z = zs[c]
        clauses.extend(([-sat,z],[-y,z],[-z,sat,y]))
    clauses.extend([-ys[a],-ys[b],-ys[c],sat] for a,b,c in itertools.combinations(C,3))
    clauses.extend([-sat,ys[a],ys[b]] for a,b in itertools.combinations(C,2))

words = [w for w in itertools.product(C,repeat=6)
         if w[0]==0 and all(w[i] <= 1+max(w[:i]) for i in range(1,6))]
assert len(words)==187
rows = []
word_counts = {}
witness = None
t0 = time.monotonic()
for j,w in enumerate(words):
    n = good = 0
    base = sum(c << (6*i) for i,c in enumerate(w))
    units = [[x(v,c)] for v,c in zip(B,w)]
    with Solver(name="g4", bootstrap_with=clauses+units) as s:
        while s.solve():
            model = s.get_model()
            colors = [next(c for c in C if model[x(v,c)-1]>0) for v in range(25)]
            code = base
            block = []
            passes = True
            for i,(v,zs) in enumerate(zip(B,maskvars)):
                m = sum(1<<c for c,z in enumerate(zs) if model[z-1]>0)
                actual = {colors[u] for u in G[v]}
                assert m == (15 if len(actual)>=3 else sum(1<<c for c in actual))
                code |= m << (6*i+2)
                block.extend(-model[z-1] for z in zs)
                passes &= len(actual)>=min(3,G.degree(v))
            if n==0 or (passes and witness is None):
                assert all(len({colors[u] for u in G[v]})>=min(3,G.degree(v))
                           for v in G if v not in B)
            if passes and witness is None:
                witness = ''.join(map(str,colors))
            rows.append(code)
            n += 1
            good += int(passes)
            s.add_clause(block)
    word_counts[''.join(map(str,w))] = (n,good)
    if (j+1)%40 == 0:
        print("completed words",j+1,"rows",len(rows),"seconds",round(time.monotonic()-t0,1),flush=True)

arr = np.array(sorted(rows),dtype=np.uint64)
assert len(np.unique(arr))==len(arr)
np.save(os.path.join(work,"root.npy"),arr)
with open(os.path.join(work,"words.json"),"w") as out:
    json.dump(word_counts,out)
proper = lambda w: all(w[i-1]!=w[i] for i in range(6))
print("root joint rows",len(rows),"currently passing rows",sum(g for n,g in word_counts.values()))
print("trace orbits feasible / passing",sum(n>0 for n,g in word_counts.values()),
      sum(g>0 for n,g in word_counts.values()))
print("proper trace orbits total / feasible / passing",sum(proper(w) for w in words),
      sum(proper(w) and n>0 for w,(n,g) in word_counts.items()),
      sum(proper(w) and g>0 for w,(n,g) in word_counts.items()))
print("example label-order coloring",witness,"seconds",round(time.monotonic()-t0,2))
```
