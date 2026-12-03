```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

def edge(u, v):
    return (min(u, v), max(u, v))

base = {(0,7),(1,12),(2,5),(3,6),(4,8),(9,13),(10,14),(11,15)}
for start, n in [(0,7),(7,9)]:
    base.update(edge(start+i, start+(i+1)%n) for i in range(n))
removed = {(3,4),(4,5),(11,12),(12,13)}
assert len(base) == 24 and removed <= base
base = sorted(base - removed)
frag = [(0,1),(0,5),(1,2),(1,6),(2,7),(3,5),(3,6),(4,6),(4,7),(5,7)]
ports = (0,2,3,4)
targets = ((3,4,11,12), (5,4,13,12))
P = list(permutations(range(4)))

def instance(p, q):
    E = base.copy()
    for off in (16,24):
        E.extend((off+u,off+v) for u,v in frag)
    for off, t, perm in zip((16,24), targets, (p,q)):
        E.extend((t[perm[i]],off+h) for i,h in enumerate(ports))
    G = nx.Graph()
    G.add_nodes_from(range(32))
    G.add_edges_from(E)
    assert len(E) == G.number_of_edges() == 48
    assert nx.is_connected(G) and all(d == 3 for _,d in G.degree())
    return G, E

def solve(G, E):
    def x(i,c):
        return 6*i+c+1
    clauses = []
    for i in range(48):
        vs = [x(i,c) for c in range(6)]
        clauses.append(vs)
        clauses.extend([-a,-b] for a,b in combinations(vs,2))
    for (i,e),(j,f) in combinations(enumerate(E),2):
        if set(e).intersection(f):
            colors = range(6)
        elif any(G.has_edge(u,v) for u in e for v in f):
            colors = range(2,6)
        else:
            continue
        clauses.extend([-x(i,c),-x(j,c)] for c in colors)
    with Glucose4(bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        pos = set(v for v in s.get_model() if v > 0)
    return tuple(next(c for c in range(6) if x(i,c) in pos) for i in range(48))

def check(G, E, word):
    L = nx.line_graph(G)
    label = {edge(*e): e for e in L}
    D = dict(nx.all_pairs_shortest_path_length(L))
    mins = []
    for c in range(6):
        group = [label[e] for e,k in zip(E,word,strict=True) if k == c]
        m = min((D[e][f] for e,f in combinations(group,2)),default=float('inf'))
        assert m >= (2 if c < 2 else 3)
        mins.append(m)
    H = nx.Graph()
    H.add_nodes_from(G)
    H.add_edges_from(e for e,k in zip(E,word) if k < 2)
    assert max(dict(H.degree()).values()) <= 2 and nx.is_bipartite(H)
    return tuple(mins)

F = nx.Graph(frag)
group = {tuple(ports.index(a[h]) for h in ports)
         for a in nx.isomorphism.GraphMatcher(F,F).isomorphisms_iter()}
rep = {p:min(tuple(p[i] for i in a) for a in group) for p in P}
def digits(seq):
    return ''.join(map(str,seq))

print("port actions", sorted(map(digits,group)), flush=True)
neg = []
rows = Counter()
for p,q in product(P,repeat=2):
    G,E = instance(p,q)
    w = solve(G,E)
    if w is None:
        neg.append((p,q))
        print("unrestricted UNSAT; needs proof check:",p,q,flush=True)
        continue
    m = check(G,E,w)
    rows[(rep[p],rep[q])] += 1
    if (p,q) == (rep[p],rep[q]):
        print("representative",digits(p),digits(q), "word",digits(w),
              "sizes",tuple(w.count(c) for c in range(6)), "minima",m,flush=True)
print("checked SAT",sum(rows.values()),"UNSAT",len(neg),"total",len(P)**2)
print("checked SAT by representative",[(digits(p),digits(q),n) for (p,q),n in sorted(rows.items())])
```
