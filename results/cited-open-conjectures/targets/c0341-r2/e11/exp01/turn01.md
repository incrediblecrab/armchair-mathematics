```python
from itertools import product, combinations
from collections import Counter
import networkx as nx

D = (1, 2, 3)
def ok(a, b, c):
    return 2*max(a,b,c) <= a+b+c <= 7

P4 = list(combinations(range(4), 2))
# Separator is (1,u,4,v); patch interiors are E=z,F=0.
faces = [(0,1,4),(1,2,4),(2,4,5),(2,3,5),(0,3,5),(0,4,5)]
P6 = list(combinations(range(6), 2))
edges = sorted({e for f in faces for e in combinations(f, 2)})
def turn(s):
    t = dict(zip(P4,s))
    return tuple(t[tuple(sorted(((a+1)%4,(b+1)%4)))] for a,b in P4)

states = {}
totals = {}
bare = Counter()
for s in product(D, repeat=6):
    t = dict(zip(P4,s))
    if not all(ok(t[a,b],t[a,c],t[b,c]) for a,b,c in combinations(range(4),3)):
        continue
    rows = [r for r in product(D,repeat=4)
            if all(ok(t[a,b],r[a],r[b]) for a,b in P4)]
    seen = set()
    for r,h in product(rows,repeat=2):
        for g in D:
            if all(ok(a,b,g) for a,b in zip(r,h)):
                seen.add((r[0],r[1],r[2],h[0],h[2],h[3],g))
    states[s] = len(seen)
    cnt = 0
    for a,b,c,d,e,f,g in seen:
        vals = [(t[0,1],a,b),(t[1,2],b,c),(c,e,g),
                (t[2,3],e,f),(t[0,3],d,f),(a,d,g)]
        choices = sum(sorted(v)==[1,2,2] for v in vals)
        cnt += 1 << choices
        bare[choices] += 1
    totals[s] = cnt

H = nx.Graph()
for f in faces:
    H.add_edges_from(combinations(f,2))
rot = {0:1,1:2,2:3,3:0,4:6,5:7}
other = [tuple(rot[i] for i in f) for f in faces]
for f in other:
    H.add_edges_from(combinations(f,2))
aut = list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
orb = {min(tuple(sorted(p[i] for i in f)) for p in aut) for f in faces+other}
print("face orbit representatives", sorted(orb), "automorphisms",len(aut))
print("ordered seam metrics",len(states),"distinct bare patches",sum(states.values()))
print("patches by number of binary child choices",sorted(bare.items()))
print("fully filled patch states",sum(totals.values()),"maximum per seam",max(totals.values()))
print("matched full/full pairs",sum(n*totals[turn(s)] for s,n in totals.items()))
```
