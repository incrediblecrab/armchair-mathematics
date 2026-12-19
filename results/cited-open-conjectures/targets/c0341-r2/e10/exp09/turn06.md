```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

G = nx.dodecahedral_graph()
faces = [(0,1,2,3,19),(0,1,8,9,10),(0,10,11,18,19)]
colors = [sum(1<<i for i in p) for p in combinations(range(5),2)]
per = [[colors.index(sum(1<<p[i] for i in range(5) if a>>i&1)) for a in colors]
       for p in permutations(range(5))]
oid = {}
for t in product(range(10),repeat=3):
    if t not in oid:
        h = len(set(oid.values()))
        for p in per:
            oid[tuple(p[i] for i in t)] = h
assert len(set(oid.values())) == 15
for (a,b,c),i in oid.items():
    u,v,w = colors[a],colors[b],colors[c]
    assert (i<10) == bool(u&v)
    assert (i<9) == bool(u&v and (u==v or w&(u|v)))
print("Disk masks decoded: 1023 iff flank pairs intersect; 511 additionally "
      "requires equal flanks or a center/flank overlap.", flush=True)

def edge(a,b):
    return tuple(sorted((a,b)))
def var(v,a):
    return 1+10*v+a
edges = sorted(edge(u,v) for u,v in G.edges)
def solver():
    S = Solver(name='g4')
    for v in G:
        S.add_clause([var(v,a) for a in range(10)])
        for a,b in combinations(range(10),2):
            S.add_clause([-var(v,a),-var(v,b)])
    for i,(u,v) in enumerate(edges):
        for a,b in product(range(10),repeat=2):
            if colors[a]&colors[b]:
                S.add_clause([-var(u,a),-var(v,b)]+([201+i] if a!=b else []))
    return S
def model(S):
    pos = set(S.get_model())
    return tuple(next(a for a in range(10) if var(v,a) in pos) for v in range(20))
S = solver()
assert S.solve(assumptions=[-201-i for i in range(30)]+[var(0,0)])
base = model(S)
S.delete()
print("Direct core coloring, lexicographic pair indices:", base, flush=True)

# A marked disk has its strongest mask 511, hence *both* edges at its
# distinguished rim vertex are repaired. Drop every other relaxation.
# An unmarked disk is conservatively required to satisfy 1023 even if
# its actual mask is 32767. Test all placements and all marked subsets.
S = solver()
centers = []
for j,f in enumerate(faces):
    row = []
    for a,v in enumerate(f):
        l,r = f[(a-1)%5],f[(a+1)%5]
        row.append((v,l,r))
        for (i,k,h),orb in oid.items():
            tail = [-var(l,i),-var(r,k),-var(v,h)]
            if orb >= 10:
                S.add_clause(tail+[-(231+5*j+a)])
            if orb >= 9:
                S.add_clause(tail+[-(246+5*j+a)])
    centers.append(row)

stats = Counter()
fails = []
examples = {}
for ori in product(range(5), repeat=3):
    z = [centers[j][a] for j,a in enumerate(ori)]
    for mark in range(8):
        active = {v for j,(v,l,r) in enumerate(z) if mark>>j&1}
        relax = {edge(v,b) for j,(v,l,r) in enumerate(z) if mark>>j&1 for b in (l,r)}
        ass = [-201-i for i,e in enumerate(edges) if e not in relax]
        ass += [(246 if mark>>j&1 else 231)+5*j+a for j,a in enumerate(ori)]
        free = set(active)
        for radius in range(5):
            if S.solve(assumptions=ass+[var(v,base[v]) for v in G if v not in free]):
                t = model(S)
                assert all(t[u]!=t[v] and (e in relax or not colors[t[u]]&colors[t[v]])
                           for e in edges for u,v in [e])
                assert all(oid[t[l],t[r],t[v]] < (9 if mark>>j&1 else 10)
                           for j,(v,l,r) in enumerate(z))
                stats[mark.bit_count(),radius]+=1
                examples.setdefault(radius,(ori,mark,[(v,t[v]) for v in G if t[v]!=base[v]]))
                break
            free |= {u for v in free for u in G[v]}
        else:
            assert not S.solve(assumptions=ass) or mark==0 or free!=set(G)
            fails.append((ori,mark))
print("Counts by (number marked, least free radius around marked centers):", sorted(stats.items()))
print("Examples:",examples)
print("Failed stronger tests out of 1000:",len(fails),"first:",fails[:15])
S.delete()
```
