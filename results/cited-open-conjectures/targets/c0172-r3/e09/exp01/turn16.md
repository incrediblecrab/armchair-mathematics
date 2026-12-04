```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

def edge(u, v):
    return tuple(sorted((u, v)))

def options(G, v):
    return tuple(combinations(sorted(G[v]), min(3, G.degree(v))))

def clique(t):
    return frozenset(edge(x, y) for x, y in combinations(t, 2))

def base():
    G = nx.cycle_graph(22)
    G.add_edges_from([(22,23),(22,24),(22,25),(22,26),(23,24),(25,26)])
    paths = []
    pos = 0
    for hub, k in zip((22,23,24,22,25,26), (4,3,4,4,4,3)):
        P = [j % 22 for j in range(pos, pos+k+1)]
        G.add_edges_from((hub, j) for j in P)
        paths.append((hub, P))
        pos += k
    return G, paths, list(map(int, "120023001100110011000131332"))

def seen(G, C):
    return [len({C[x] for x in G[v]}) for v in range(len(G))]

def disk_check(G, paths):
    rim = [x for h, P in paths for x in P[:-1]]
    assert len(set(rim)) == len(rim) and G.subgraph(rim).number_of_edges() == len(rim)
    assert all(G.has_edge(x,y) for x,y in zip(rim,rim[1:]+rim[:1]))
    pole = len(G)
    sphere = G.copy()
    sphere.add_edges_from((pole,x) for x in rim)
    ok, emb = nx.check_planarity(sphere)
    assert ok
    emb.check_structure()
    assert sphere.number_of_edges() == 3*len(sphere)-6
    assert sum(nx.triangles(sphere).values()) == 3*(2*len(sphere)-4)
    return rim

G, paths, C = base()
rim = disk_check(G,paths)
counts = seen(G,C)
print("base n,m,b,bounded triangles, degrees, optimum map, seen:",
      len(G),G.number_of_edges(),len(rim),G.number_of_edges()-len(G)+1,
      dict(sorted(Counter(dict(G.degree()).values()).items())),''.join(map(str,C)),counts,flush=True)
assert all(s>=min(3,G.degree(v)) for v,s in enumerate(counts))

fixed = frozenset().union(*(clique(tuple(G[v])) for v in rim if G.degree(v)==3))
J = [v for v in rim if G.degree(v)!=3]
choices = [[clique(t) for t in options(G,v)] for v in J]
B = nx.empty_graph(len(G))
B.add_edges_from(fixed)
assert nx.check_planarity(B)[0]
levels = [Counter() for _ in range(len(J)+1)]
levels[0]["planar"] = 1
def visit(i):
    if i == len(J):
        return
    for t in choices[i]:
        new = [e for e in t if not B.has_edge(*e)]
        B.add_edges_from(new)
        if nx.check_planarity(B)[0]:
            levels[i+1]["planar"] += 1
            visit(i+1)
        else:
            levels[i+1]["first_nonplanar"] += 1
        B.remove_edges_from(new)
visit(0)
excluded = sum(s["first_nonplanar"]*4**(len(J)-i) for i,s in enumerate(levels))
assert excluded == 4**6 and levels[-1]["planar"] == 0
print("junctions in order",J,"fixed edges",len(fixed),"raw prefix counts",
      [(s['planar'],s['first_nonplanar']) for s in levels],
      "excluded boundary assignments",excluded,flush=True)

# Was every individual rim demand needed for this boundary-only obstruction?
def omitted(omit):
    V = [v for v in rim if v!=omit]
    H = nx.empty_graph(len(G))
    rows = []
    for v in V:
        opts = options(G,v)
        if len(opts)==1:
            H.add_edges_from(clique(opts[0]))
        else:
            rows.append(opts)
    def dfs(i):
        if not nx.check_planarity(H)[0]:
            return False
        if i==len(rows):
            return True
        for t in rows[i]:
            new = [e for e in clique(t) if not H.has_edge(*e)]
            H.add_edges_from(new)
            if dfs(i+1):
                return True
            H.remove_edges_from(new)
        return False
    return dfs(0)
omissions = [v for v in rim if omitted(v)]
print("single rim demands whose omission admits a planar boundary union:",omissions,flush=True)
assert omissions == rim

def expand(G, paths, C, i):
    h, P = paths[i]
    l, a, b, r = P[:4]
    assert set(G[a])=={h,l,b} and set(G[b])=={h,a,r}
    rim = [j for _,Q in paths for j in Q[:-1]]
    oldrows = {v:set(options(G,v)) for v in rim}
    x,y = len(G),len(G)+1
    cx, = set(range(4)) - {C[l],C[b],C[h]}
    cy, = set(range(4)) - {C[a],C[r],C[h]}
    C.extend((cx,cy))
    G.remove_edge(a,b)
    G.add_edges_from([(a,x),(x,y),(y,b),(h,x),(h,y)])
    P[2:2] = [x,y]
    # The forced cliques centred at y and x contain xb and ya respectively.
    # Their contractions project every surviving boundary choice to an old one.
    assert edge(x,b) in clique(options(G,y)[0]) and edge(y,a) in clique(options(G,x)[0])
    f = {x:b,y:a}
    for v in rim:
        images = {tuple(sorted(f.get(u,u) for u in t)) for t in options(G,v)}
        assert images == oldrows[v]
    assert all(s>=min(3,G.degree(v)) for v,s in enumerate(seen(G,C)))

trials = 0
for mask in product((0,1), repeat=6):
    H, P, c = base()
    for i, inc in enumerate(mask):
        if inc:
            expand(H,P,c,i)
            trials += 1
    disk_check(H,P)
H,P,c = base()
for i in list(range(6))*5:
    expand(H,P,c,i)
    trials += 1
rim2 = disk_check(H,P)
print("two-vertex witness-obstruction projections and coloring lifts checked:",trials,
      "including all 64 subsets of the six runs; iterated example (n,b,D):",
      (len(H),len(rim2),sum(max(0,min(3,H.degree(v))-s) for v,s in enumerate(seen(H,c)))),
      flush=True)
```
