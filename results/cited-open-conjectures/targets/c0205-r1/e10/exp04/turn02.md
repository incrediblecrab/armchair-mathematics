```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

# Rebuild the sole short-side DP survivor; the centers have opposite colors.
F = nx.Graph()
for b in (0, 9):
    for i, j in [(0,1),(1,2),(0,3),(3,4),(4,5),(0,6),(6,7),(7,8)]:
        F.add_edge(b+i, b+j)
    for i, d in nx.single_source_shortest_path_length(F, b).items():
        F.nodes[i]["c"] = (d + b) % 2

C = [sorted(i for i in F if F.nodes[i]["c"] == c) for c in (0,1)]
leaves = sorted(i for i in F if F.degree(i) == 1)
gates = [(t,h) for t,h in product(*C) if not F.has_edge(t,h)]
aut = list(nx.isomorphism.GraphMatcher(
    F, F, node_match=nx.isomorphism.categorical_node_match("c", -1)
).isomorphisms_iter())
def canon(mark):
    return min(tuple(p[i] for i in mark) for p in aut)

# Each component has 8 edges and 3 leaves: total charge 8*12 equals
# total capacity 9*11-3. Thus every leaf spends 10. After reversal if
# necessary, its arc enters v and |L|-1=10, so |R|=3 and |R union S|=6.
# Enumerate all such six-sets, even allowing R to be impure. Leave the
# matching and all light gateway arcs free: failure here rejects every
# fixing of them without enumerating any interior adjacency matrices.
def check(tg, hg, leaf):
    c = F.nodes[leaf]["c"]
    gh, gt = (tg, hg) if c == 0 else (hg, tg)
    head = dict(zip([i for i in C[c] if i != gh], range(8)))
    tail = dict(zip([i for i in C[1-c] if i != gt], range(8,16)))
    head[gh] = tail[gt] = 16
    P = {head[h]: {tail[t] for t in F[h]} for h in head}
    X = set(range(8))
    V = set(range(17))
    v = head[leaf]
    u, = P[v]
    hist = Counter()
    witnesses = 0
    for five in combinations(sorted(V - {u,v}), 5):
        W = set(five) | {v}   # W = R union S; u must be outside W
        if len((W - {v}) & X) < 4:
            continue          # the four other predecessors of v are in X
        partners = []
        for a in five:
            nonX = (W - {a}) - X
            if a in P:
                # indegree 5, so all five other elements of W must enter a.
                # This checks both mandatory and forbidden heavy incidences.
                ok = P[a] == nonX
            else:
                # indegree 4; at most one predecessor in X (three-matching).
                ok = len(nonX) + min(1, len(W & X)) >= 4
            if ok:
                partners.append(a)
        hist[len(partners)] += 1
        witnesses += len(list(combinations(partners, 2)))
    return hist, witnesses

reps = sorted({canon((t,h,l)) for t,h in gates for l in leaves})
aggregate = Counter()
byrole = Counter()
supported = []
for t,h,l in reps:
    hist, n = check(t,h,l)
    aggregate.update(hist)
    a, = F[l]
    role = ("gateway leaf" if l in (t,h) else
            "gateway neighbor" if a in (t,h) else "neither endpoint")
    byrole[role,n] += 1
    if n:
        supported.append(((t,h,l), n))
print("automorphisms, labelled gates, gate orbits, leaves:",
      len(aut), len(gates), len({canon(g) for g in gates}), len(leaves))
print("labelled gate/leaf cases, orbits:",len(gates)*len(leaves),len(reps))
print("six-sets by number of eligible R partners:",sorted(aggregate.items()))
print("orbit counts by (gateway role, number of supported cuts):", sorted(byrole.items()))
print("surviving gate/leaf representatives:", supported)
```
