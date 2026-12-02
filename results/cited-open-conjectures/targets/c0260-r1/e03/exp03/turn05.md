```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Minisat22

n = 17
seed = (0,3,11,9,16,10,5,2,4,13,15,12,7,1,8,6,14)

def instance(p):
    E = ([(i,(i+1)%n) for i in range(n)] +
         [(n+i,n+(i+1)%n) for i in range(n)] +
         [(i,n+p[i]) for i in range(n)])
    G = nx.Graph()
    G.add_nodes_from(range(2*n))
    G.add_edges_from(E)
    ix = {frozenset(e): i for i,e in enumerate(E)}
    L = nx.relabel_nodes(nx.line_graph(G), lambda e: ix[frozenset(e)])
    return G, dict(nx.all_pairs_shortest_path_length(L))

# Independent seed identification checks. A cyclic cut of size <=4
# must split each ring twice, with no crossing spoke: otherwise one
# shore is acyclic or all 17 spokes cross.
G, _ = instance(seed)
common = {}
for k in range(2,9):
    intervals = {frozenset((i+t)%n for t in range(k)) for i in range(n)}
    common[k] = sum(frozenset(seed[j] for j in I) in intervals for I in intervals)
assert not any(common.values())
cycles = []
for u,v in G.edges():
    H = G.copy()
    H.remove_edge(u,v)
    cycles.append(nx.shortest_path(H,u,v))
C = min(cycles,key=len)
assert len(C) == len(nx.edge_boundary(G,C)) == 5
assert not nx.is_forest(G.subgraph(set(G)-set(C)))
print("Common intervals by length:",common,"; 5-cut cycle:",C)

# Enumerate perfect matchings directly in the cubic graph. A Tait coloring
# exists iff some perfect matching has an all-even cycle complement.
mate = {}
oddcounts = Counter()
def match(left):
    if left:
        u = min(left)
        for v in G[u]:
            if v in left:
                mate[u],mate[v] = v,u
                match(left-{u,v})
        return
    unseen = set(G)
    odd = 0
    while unseen:
        u = min(unseen)
        prev, length = -1, 0
        while u in unseen:
            unseen.remove(u)
            v = next(w for w in G[u] if w != prev and w != mate[u])
            prev,u = u,v
            length += 1
        odd += length % 2
    oddcounts[odd] += 1
match(set(G))
assert sum(oddcounts.values()) and not oddcounts[0]
print("Seed perfect matchings by number of odd complement cycles:",sorted(oddcounts.items()))

# Compress all 18 witnesses: use identical ring colors in every graph,
# and reuse a spoke word whenever all the full-distance constraints allow it.
def var(i,c):
    return 4*i+c+1

base = []
for i in range(n):
    x = [var(i,c) for c in range(4)]
    base.append(x)
    base.extend([-a,-b] for a,b in combinations(x,2))

def word(clauses):
    with Minisat22(bootstrap_with=base) as s:
        for cl in sorted(clauses):
            s.add_clause(cl)
        if s.solve():
            m = set(s.get_model())
            return tuple(next(c+2 for c in range(4) if var(i,c) in m) for i in range(n))

ds, conflicts = {}, {}
for k in range(-1,n):
    p = list(seed)
    if k >= 0:
        j = (k+1)%n
        p[k],p[j] = p[j],p[k]
    _, d = instance(p)
    ds[k] = d
    clauses = set()
    for i in range(n):
        for ring in range(2):
            if d[2*n+i][ring*n] <= 2:
                clauses.add((-var(i,ring),))
        for j in range(i):
            if d[2*n+i][2*n+j] <= 2:
                clauses.update((-var(j,c),-var(i,c)) for c in range(4))
    conflicts[k] = clauses

def group(order):
    groups = []
    for k in order:
        for ids,clauses in groups:
            if word(clauses | conflicts[k]) is not None:
                ids.append(k)
                clauses.update(conflicts[k])
                break
        else:
            assert word(conflicts[k]) is not None
            groups.append(([k],conflicts[k].copy()))
    return groups

keys = list(conflicts)
orders = [q[h:]+q[:h] for q in (keys,keys[::-1]) for h in range(len(q))]
groups = min((group(q) for q in orders),key=len)
rings = [2]+[0,1]*8+[3]+[0,1]*8
print("Common ring words:", "".join(map(str,rings[:n])), "".join(map(str,rings[n:])))
mins, checks = [51]*6, [0]*6
for ids,clauses in groups:
    w = word(clauses)
    colors = rings+list(w)
    for k in ids:
        for a,b in combinations(range(51),2):
            c = colors[a]
            if c == colors[b]:
                distance = ds[k][a][b]
                assert distance >= (2 if c < 2 else 3)
                checks[c] += 1
                mins[c] = min(mins[c],distance)
    print("Swaps",sorted(ids),"spoke word","".join(map(str,w)))
assert sorted(k for ids,_ in groups for k in ids) == keys
print("Same-color pairs checked by color:",checks,"; minimum full-line distances:",mins)
```
