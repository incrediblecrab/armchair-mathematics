```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

edges = [(0,1),(1,2),(2,3),(3,4),(4,0),
         (5,7),(7,9),(6,9),(6,8),(8,5)] + [(v,v+5) for v in range(5)]
P = nx.Graph(edges)
inside = [e for e in edges if e not in [(0,1),(6,9)]]
assert nx.is_connected(nx.Graph(inside))
radius = dict(A=1, B=1, C=2, D=3)

# A shortest lift path projects to a nonbacktracking base walk.
# Include walks with coincident projected endpoints, not just simple paths.
def projected_conflicts(ports, limit):
    found = set()
    def visit(path):
        if len(path) > 1 and path[-1] in ports:
            found.add(min(path, path[::-1]))
        if len(path)-1 < limit:
            for v in P[path[-1]]:
                if len(path) == 1 or v != path[-2]:
                    visit(path + (v,))
    for u in ports:
        visit((u,))
    return sorted(found)

cwalks = projected_conflicts({1,4,7}, 2)
dwalks = projected_conflicts({5,8}, 3)
print("All possible short projected C-C and D-D walks:", cwalks, dwalks)
assert cwalks == [(1,0,4), (1,2,7), (4,9,7)] and dwalks == [(5,8)]
# Only 1-0-4 crosses a join; it would need consecutive X sheets.
# Each other walk would need its one sheet to be both X and Y.

word = {"X": "?CABCDBBAA", "Y": "AABABBBCDA"}  # base vertices 0..9
def paint(kind, phase, free):
    w = word[kind]
    if phase:
        w = w.translate(str.maketrans("AB","BA"))
    return w.replace("?", free)

for kind in word:
    for t in (0,1):
        for free in "AB":
            w = paint(kind,t,free)
            assert all(w[u] != w[v] for u,v in inside)
            assert w[9] == "AB"[t] and w[6] == "BA"[t]
            if kind == "Y":
                assert w[0] == w[1] == w[9]
            else:
                assert w[0] == free and w[1] == "C"

def witness(p):
    k = len(p)
    rep = [-1]*k
    for s in range(k):
        v = s
        while rep[v] < 0:
            rep[v] = s
            v = p[v]
    start, phase = 0, [0]*k
    if k % 2:
        j = next((i for i in range(k) if rep[i] != rep[(i+1)%k]), None)
        if j is None:
            return None
        start = (j+1)%k
        phase = [int(r == rep[start]) for r in rep]
    kind = ["YX"[((i-start)%k)%2] for i in range(k)]
    return [paint(kind[i], phase[i], "BA"[phase[i-1]]) for i in range(k)]

def lift(p):
    k = len(p)
    g = nx.Graph()
    for i in range(k):
        g.add_edges_from((10*i+u, 10*i+v) for u,v in inside)
        g.add_edge(10*i+1, 10*((i+1)%k))
        g.add_edge(10*i+6, 10*p[i]+9)
    return g

# Independent distance checks in the assembled graphs, not in the low subgraph.
for k in range(2,7):
    n = 0
    for p in permutations(range(k)):
        blocks = witness(p)
        if blocks is None:
            continue
        w, g = "".join(blocks), lift(p)
        assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
        for u, ds in nx.all_pairs_shortest_path_length(g, cutoff=3):
            assert all(v == u or w[v] != w[u] or d > radius[w[u]]
                       for v,d in ds.items())
        low = g.subgraph(i for i,c in enumerate(w) if c in "AB")
        assert (w.count("C"), w.count("D"), low.number_of_edges()) == (
            k+k//2, k, 9*k-3*(k//2))
        if k in (4,5) and p == (1,0,*range(2,k)):
            mins = {c:min(d for u,ds in nx.all_pairs_shortest_path_length(g)
                          for v,d in ds.items() if u<v and w[u]==w[v]==c)
                    for c in "ABCD"}
            print("Transposition witness:", k, blocks, "minimum distances:", mins)
        n += 1
    print("k, eligible labelled permutations checked:", k, n)

# A fixed sheet of sigma contains Petersen minus edge 01. Test every
# possible restriction of C with D absent, using internal distances
# (which can only be longer than distances in the assembled graph).
F = P.copy()
F.remove_edge(0,1)
ds = dict(nx.all_pairs_shortest_path_length(F))
packs = []
repairs = []
for r in range(11):
    for S in combinations(range(10),r):
        if all(ds[u][v] > 2 for u,v in combinations(S,2)):
            packs.append(frozenset(S))
            if nx.is_bipartite(F.subgraph(set(F)-set(S))):
                repairs.append(S)
print("Petersen-01: C-packings by size:", sorted(Counter(map(len,packs)).items()),
      "bipartite remainders:", repairs)
assert not repairs
for S in packs:
    if not any(S < T for T in packs):
        H = F.subgraph(set(F)-S)
        cycle = min((z for z in nx.cycle_basis(H) if len(z)%2), key=len)
        print("Maximal C / surviving odd cycle:", sorted(S), cycle)
```
