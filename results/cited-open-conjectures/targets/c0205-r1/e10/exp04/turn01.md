```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Colors 0 and 1 are heavy tail and heavy head copies, respectively.
# At each copy Lemma 2.1 gives capacity 17-1-5=11 for disjoint
# nonneighbors. A leaf has capacity 10: attaining 11 would force
# a two-vertex opposite fragment and a second incident heavy edge.
# Thus a tree with m edges and f leaves has 12*m <= 11*(m+1)-f.
def treecode(T):
    def rec(v, p):
        return str(T.nodes[v]["c"]) + "(" + "".join(sorted(
            rec(w, v) for w in T[v] if w != p)) + ")"
    return min(rec(v, -1) for v in nx.center(T))

def shape(T):
    branch = [v for v in T if T.degree(v) >= 3]
    if not branch:
        return "P" + str(len(T))
    if len(branch) == 1:
        d = nx.single_source_shortest_path_length(T, branch[0])
        return "arms" + str(sorted(d[v] for v in T if T.degree(v) == 1))
    return "tree:" + nx.to_graph6_bytes(T, header=False).decode().strip()

types = {}
for n in (8, 9, 10):  # two components, total 18; each has order <=10
    bycode = {}
    for T in nx.nonisomorphic_trees(n):
        leaves = sum(T.degree(v) == 1 for v in T)
        if n - 1 + leaves > 11:
            continue
        colors = nx.bipartite.color(T)
        for flip in range(2):
            A = T.copy()
            nx.set_node_attributes(A, {v: c ^ flip for v,c in colors.items()}, "c")
            bycode[treecode(A)] = A
    types[n] = bycode

def short_side_feasible(T):
    # Forbid a 6-or-larger pure side, after the cover test below.
    # An edge assigns |R|-1 to its tail and |L|-1 to its head, total 12.
    allowed = (1, 2, 3, 4, 8, 9, 10, 11)
    def visit(v, p):
        cost = sum(visit(w, v) for w in T[v] if w != p)
        cap = 11 - (T.degree(v) == 1)
        if p is None:
            return cost <= cap
        return min((12-a for a in allowed if cost+a <= cap), default=1000)
    return visit(next(iter(T)), None)

def orbit_counts(F):
    H = [v for v in F if F.nodes[v]["c"] == 1]
    T = [v for v in F if F.nodes[v]["c"] == 0]
    E = {(t,h) for t in T for h in F[t]}
    assert len(E) == 16 and len(T) == len(H) == 9
    # A gateway is a distinguished nonadjacent tail/head pair (no loop).
    G = set(product(T,H)) - E
    match = nx.algorithms.isomorphism.categorical_node_match("c", -1)
    totals = [0]*4
    aut = 0
    for p in nx.algorithms.isomorphism.GraphMatcher(F,F,node_match=match).isomorphisms_iter():
        aut += 1
        efix = [(u,v) for u,v in E if p[u] == u and p[v] == v]
        gfix = [(u,v) for u,v in G if p[u] == u and p[v] == v]
        totals[0] += len(efix)
        totals[1] += len(gfix)
        totals[2] += len(efix)*len(gfix)
        totals[3] += sum(t == u or h == v for t,h in gfix for u,v in efix)
    assert all(a % aut == 0 for a in totals)
    return [a//aut for a in totals]

stats = defaultdict(Counter)
survivors = []
for a,b in [(8,10),(9,9)]:
    for (ca,A),(cb,B) in product(types[a].items(),types[b].items()):
        if a == b and ca > cb:
            continue
        F = nx.disjoint_union(A,B)
        if sum(F.nodes[v]["c"] for v in F) != 9:
            continue
        counts = orbit_counts(F)
        st = stats[(a,b)]
        st["colored_forests"] += 1
        for key,val in zip(("edge_rooted","gateway_marked","gateway_and_root",
                            "gateway_and_incident_root"), counts):
            st[key] += val
        # A pure L of size >=6 forces R disjoint from Y: a y in R
        # would have <=9-|L| predecessors, including its matching arc.
        # Dually for pure R. A double-pure cut leaves exactly four of
        # the 18 copies outside L_tail union R_head, even when g is in S.
        incident = {v: sum(1<<j for j,e in enumerate(F.edges()) if v in e) for v in F}
        maxcover = max((incident[i]|incident[j]|incident[k]|incident[l]).bit_count()
                       for i,j,k,l in combinations(F,4))
        st["min_crossing_"+str(16-maxcover)] += 1
        assert 16-maxcover > 1
        if short_side_feasible(A) and short_side_feasible(B):
            st["short_side_survivors"] += 1
            survivors.append((shape(A),shape(B),counts,ca,cb))
for split,c in stats.items():
    print(split,dict(sorted(c.items())))
print("surviving colored forests (no quotient by global reversal):",survivors)
```
