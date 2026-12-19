```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

V = range(5)
K = list(combinations(V, 2))
P = list(combinations(range(15), 2))
C = range(6)  # 0,1 ordinary; 2,3,4,5 strong

def tile(t):
    half = {}
    for v in V:
        n = sorted(set(V) - {v})
        for u in n:
            half[v, u] = 2*v + int(u not in (n[0], n[1+t[v]]))
    # Ten lifted edges in lexicographic K5 order, then five split edges.
    E = [(half[u,v], half[v,u]) for u,v in K] + [(2*v, 2*v+1) for v in V]
    G = nx.Graph()
    G.add_nodes_from(range(10))
    G.add_edges_from(E)
    assert E[0] == (0, 2) and len(G.edges) == 15 and all(d == 3 for _,d in G.degree())
    return G, E

def var(i,c):
    return 1 + 6*i + c

def solve_tile(t):
    G, E = tile(t)
    cnf = [[var(0,0)]]
    for i in range(15):
        cnf.append([var(i,c) for c in C])
        cnf.extend([ -var(i,c), -var(i,d)] for c,d in combinations(C,2))
    adjmask = nearmask = 0
    for bit,(i,j) in enumerate(P):
        adjacent = bool(set(E[i]) & set(E[j]))
        near = adjacent or any(G.has_edge(x,y) for x in E[i] for y in E[j])
        adjmask |= int(adjacent) << bit
        nearmask |= int(near) << bit
        if near:
            for c in (C if adjacent else range(2,6)):
                cnf.append([-var(i,c), -var(j,c)])
    with Minisat22(bootstrap_with=cnf) as s:
        if not s.solve():
            return (adjmask,nearmask), None
        m = set(s.get_model())
    w = tuple(next(c for c in C if var(i,c) in m) for i in range(15))
    def strong_at(x,w):
        return {c for e,c in zip(E,w) if x in e and c >= 2}
    a,b = (strong_at(x,w) for x in E[0])
    assert not (a & b) and max(len(a),len(b)) <= 2
    p = next((0,1)+q for q in permutations(range(2,6))
             if all(q[c-2] in (2,3) for c in a) and all(q[c-2] in (4,5) for c in b))
    w = tuple(p[c] for c in w)
    assert w[0] == 0 and strong_at(0,w) <= {2,3} and strong_at(2,w) <= {4,5}
    # Independent verifier: shortest paths in the actual intact line graph.
    D = dict(nx.all_pairs_shortest_path_length(nx.line_graph(G)))
    assert all(w[i] != w[j] or D[E[i]][E[j]] >= 2 + int(w[i] >= 2) for i,j in P)
    return (adjmask,nearmask), w

T = list(product(range(3), repeat=5))
data = [solve_tile(t) for t in T]
good = [k for k,(_,w) in enumerate(data) if w is not None]
print("ordinary-0 SAT, exceptions:", len(good), len(T)-len(good))
print("exception parameters:", [T[k] for k,(_,w) in enumerate(data) if w is None])

# Compress the positive certificates. A template may be relabeled by any
# K5 permutation preserving the unordered marked edge, then palette-normalized.
maps = []
for p in permutations(V):
    if set(p[:2]) == {0,1}:
        maps.append([K.index(tuple(sorted((p[u],p[v])))) for u,v in K] + [10+p[v] for v in V])
def images(w):
    for dest in maps:
        z = [None]*15
        for i,j in enumerate(dest):
            z[j] = w[i]
        yield tuple(z)
def equal_masks(w):
    ordinary = strong = 0
    for bit,(i,j) in enumerate(P):
        if w[i] == w[j]:
            if w[i] < 2:
                ordinary |= 1 << bit
            else:
                strong |= 1 << bit
    return ordinary,strong

templates = sorted({min(images(data[k][1])) for k in good})
cover = {}
for w in templates:
    tests = [equal_masks(z) for z in images(w)]
    cover[w] = {k for k,((a,b),_) in enumerate(data)
                if any(not (a & x or b & y) for x,y in tests)}
todo = set(good)
print("template words (10 lifted, 5 split), newly covered parameters:")
while todo:
    w = max(templates, key=lambda x: len(todo & cover[x]))
    hit = todo & cover[w]
    assert hit
    print("".join(map(str,w)), len(hit))
    todo -= hit

if len(good) == len(T):
    # Directly check one heterogeneous ring using every certified parameter.
    R = nx.Graph()
    classes = [set() for _ in C]
    def add(x,y,c):
        assert not R.has_edge(x,y)
        R.add_edge(x,y)
        classes[c].add(tuple(sorted((x,y))))
    for k,t in enumerate(T):
        _, E = tile(t)
        w = data[k][1]
        for (x,y),c in zip(E[1:],w[1:]):
            add(10*k+x,10*k+y,c)
        add(10*k+2,10*((k+1) % len(T)),0)
    assert all(d == 3 for _,d in R.degree())
    for c,F in enumerate(classes):
        ends = [x for e in F for x in e]
        assert len(set(ends)) == len(ends)
        if c >= 2:
            assert {tuple(sorted(e)) for e in R.subgraph(ends).edges} == F
    print("verified ring: vertices, edges, class sizes:", len(R), R.number_of_edges(), list(map(len,classes)))
    print("normalized witness for 00000:", "".join(map(str,data[0][1])))
```
