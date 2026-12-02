```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

# Realize the six-link failure from turn 1, and independently check an
# unrestricted coloring against shortest-path distances in its line graph.
G = nx.Graph()
for i in range(4):
    G.add_edges_from(combinations(range(3*i, 3*i+3), 2))
G.add_edges_from([(0,3),(6,9),(1,7),(4,10),(2,11),(5,8)])
E = sorted(tuple(sorted(e)) for e in G.edges)
L = nx.line_graph(G)
L = nx.relabel_nodes(L, {e:tuple(sorted(e)) for e in L})
D = dict(nx.all_pairs_shortest_path_length(L))
with Glucose4() as s:
    for i in range(len(E)):
        row = list(range(6*i+1, 6*i+7))
        s.add_clause(row)
        for a,b in combinations(row,2):
            s.add_clause([-a,-b])
    for i,j in combinations(range(len(E)),2):
        for c in range(6):
            if D[E[i]][E[j]] <= 1+(c>=2):
                s.add_clause([-(6*i+c+1),-(6*j+c+1)])
    assert s.solve()
    model = set(s.get_model())
    word = [next(c for c in range(6) if 6*i+c+1 in model) for i in range(len(E))]
assert all(word[i]!=word[j] or D[E[i]][E[j]]>=2+(word[i]>=2)
           for i,j in combinations(range(len(E)),2))
def pm(rest):
    if not rest:
        yield []
        return
    a = min(rest)
    for b in sorted(set(G[a]) & rest):
        for m in pm(rest-{a,b}):
            yield [(a,b)]+m
hist = Counter()
for m in pm(set(G)):
    H = G.copy()
    H.remove_edges_from(m)
    hist[sum(len(q)%2 for q in nx.connected_components(H))] += 1
print("six-link realization:", E, "unrestricted word:", ''.join(map(str,word)),
      "2-factors by odd-cycle count:", sorted(hist.items()), flush=True)

# A stronger necessary condition for a minimum factor: no alternating ring
# using one cycle edge on each of k DISTINCT odd cycles, 2 <= k <= 4.
# Switching the ring joins the k paths into one cycle.
# Keep any three eligible distinct edges of each cycle (turn 1 proves their
# existence through the budget); forget their colors. Disjoint representatives
# after identifying paired endpoints suffice, irrespective of the colors.
shapes = {
    'T': ((0,1),(1,2),(2,0)),
    'P': ((0,1),(1,2),(2,3)),
    'A': ((0,1),(1,2),(3,4)),
    'D': ((0,1),(2,3),(4,5)),
}
floor = dict(T=3,P=5,A=5,D=7)

def kernel(types):
    gaps = [[((i,a),(i,b)) for a,b in shapes[t]] for i,t in enumerate(types)]
    parts = [sorted(set(v for e in p for v in e)) for p in gaps]
    X = {}
    for i,j in combinations(range(4),2):
        for a,b in product(parts[i],parts[j]):
            X[a,b] = len(X)+1
    def link(a,b):
        return X[min(a,b),max(a,b)]
    with Glucose4() as s:
        for part in parts:
            for a in part:
                incident = [k for e,k in X.items() if a in e]
                for x,y in combinations(incident,2):
                    s.add_clause([-x,-y])
        # Every one of the 3^4 transversals must be spoiled by an actual link.
        for trans in product(*gaps):
            s.add_clause([link(a,b) for e,f in combinations(trans,2)
                          for a,b in product(e,f)])
        for k in (2,3,4):
            for subset in combinations(range(4),k):
                for tail in permutations(subset[1:]):
                    idx = (subset[0],)+tail
                    if k>2 and idx[1]>idx[-1]:
                        continue
                    oriented = [[f for e in gaps[i] for f in (e,e[::-1])] for i in idx]
                    for ring in product(*oriented):
                        if k==2 and ring[0][0]>ring[0][1]:
                            continue
                        s.add_clause([-link(ring[h-1][1],ring[h][0]) for h in range(k)])
        s.conf_budget(18000)
        ans = s.solve_limited()
        if ans:
            model = set(s.get_model())
            return "obstruction", [e for e,k in X.items() if k in model]
        return ("excluded" if ans is False else "undecided"), s.accum_stats()['conflicts']

for ts in sorted(combinations_with_replacement(shapes,4),
                 key=lambda ts:(sum(floor[t] for t in ts),ts)):
    print("three-edge kernel", ''.join(ts), *kernel(ts), flush=True)
```
