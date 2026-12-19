```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
import networkx as nx
from pysat.solvers import Solver

# Independent census by degree-four insertions only. Deleting a degree-four
# vertex leaves a quadrilateral abcd. Filling it with ac fails precisely if
# there is an interior two-edge path from a to c; likewise for bd. Two such
# paths must meet, so their common interior vertex is joined to all four
# corners. With no separating triangles this gives just the octahedron.
# Thus one filling works unless we are at the octahedron. At orders <= 12
# the only possible minimum-degree-five seed is the 5-regular icosahedron.
def refine(G):
    col = dict(G.degree())
    while True:
        sig = {v: (col[v], tuple(sorted(col[w] for w in G[v]))) for v in G}
        types = {s: i for i, s in enumerate(sorted(set(sig.values())))}
        new = {v: types[s] for v, s in sig.items()}
        if len(set(new.values())) == len(set(col.values())):
            nx.set_node_attributes(G, new, "type")
            return tuple(sorted(Counter(sig.values()).items()))
        col = new

def insertions(level):
    buckets = defaultdict(list)
    for G in level:
        for a,b in G.edges:
            p,q = sorted(set(G[a]) & set(G[b]))
            H = G.copy()
            H.remove_edge(a,b)
            H.add_edges_from((len(G), v) for v in (a,b,p,q))
            H.graph["trace"] = G.graph["trace"] + [(a,b)]
            bucket = buckets[refine(H)]
            if not any(nx.is_isomorphic(H, K, node_match=lambda x,y: x["type"] == y["type"])
                       for K in bucket):
                bucket.append(H)
    return [H for bucket in buckets.values() for H in bucket]

def dual(G):
    triangles = sorted((a,b,c) for a in G for b in G[a] if a < b
                       for c in set(G[a]) & set(G[b]) if b < c)
    assert len(triangles) == 2*len(G)-4
    incidence = defaultdict(list)
    for i,t in enumerate(triangles):
        for e in combinations(t,2):
            incidence[e].append(i)
    A = [[] for _ in triangles]
    for i,j in incidence.values():
        A[i].append(j)
        A[j].append(i)
    assert all(len(set(row)) == 3 for row in A)
    return A,incidence

def models(A,k,all_models=False):
    def lit(i,x):
        return 1 + k*i + x
    C = [[lit(0,0)], [lit(min(A[0]),1)]]
    for i,ns in enumerate(A):
        C.append([lit(i,x) for x in range(k)])
        C.extend([-lit(i,x),-lit(i,y)] for x,y in combinations(range(k),2))
        for x in range(k):
            C.extend([-lit(i,x),-lit(j,x)] for j in ns if j > i)
            C.append([-lit(j,x) for j in ns])
        C.extend([-lit(j,x) for j,x in zip(ns,xyz)] for xyz in permutations(range(k),3))
    with Solver(name="m22", bootstrap_with=C) as S:
        while S.solve():
            pos = set(S.get_model())
            c = [next(x for x in range(k) if lit(i,x) in pos) for i in range(len(A))]
            assert all(c[i] not in {c[j] for j in ns} and len({c[j] for j in ns}) == 2
                       for i,ns in enumerate(A))
            if not all_models or next(x for x in c if x >= 2) == 2:
                yield c
            if not all_models:
                break
            S.add_clause([-lit(i,x) for i,x in enumerate(c)])

def cyclic_link(G,v):
    a = min(G[v])
    seq = [a, min(set(G[a]) & set(G[v]))]
    while True:
        w, = (set(G[seq[-1]]) & set(G[v])) - {seq[-2]}
        if w == a:
            break
        seq.append(w)
    assert len(seq) == len(G[v])
    return seq

octa = nx.cycle_graph(4)
octa.add_edges_from((i,j) for i in range(4) for j in (4,5))
octa.graph["trace"] = []
level = [octa]
for n in range(6,14):
    if n == 12:
        ico = nx.icosahedral_graph()
        ico.graph["trace"] = []
        assert not any(min(dict(G.degree()).values()) == 5 for G in level)
        level.append(ico)
    print("order", n, "generated", len(level), flush=True)
    if n in (9,10,11,13):
        hist = Counter()
        for G in level:
            if min(dict(G.degree()).values()) != 4:
                continue
            marks = [v for v in G if len(G[v]) == 5 and any(len(G[w]) == 5 for w in G[v])]
            if not marks:
                continue
            A,I = dual(G)
            c = next(models(A,3), None)
            if c is None:
                c = next(models(A,4), None)
                assert c is not None
            hist[len(set(c))] += 1
            if n == 9:
                cs = list(models(A,4,True))
                for v in marks:
                    ring = cyclic_link(G,v)
                    cnt = Counter()
                    for z in cs:
                        ds = [z[i]^z[j] for w in ring for i,j in [I[tuple(sorted((v,w)))]]]
                        assert sorted(Counter(ds).values()) == [1,1,3]
                        cnt[tuple(i for i,d in enumerate(ds) if ds.count(d) == 1)] += 1
                    if len(cnt) < 10:
                        print("exceptional face: subdivisions", G.graph["trace"], "mark", v,
                              "link", ring, "colouring orbits by singleton pair",
                              [cnt[p] for p in combinations(range(5),2)],
                              "minimum-colour witness", c, flush=True)
        print("verified exact minima", n, dict(sorted(hist.items())), flush=True)
    if n < 13:
        level = insertions(level)
```
