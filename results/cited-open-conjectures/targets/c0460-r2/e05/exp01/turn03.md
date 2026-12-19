```python
from collections import Counter
from fractions import Fraction as F
import networkx as nx

# Find the first rank where the proposed bound can strictly improve the star,
# first for A=6, then allowing the full family of truncations in the hypothesis.
def excess_lower(g, A):
    need = (A + 6)*(g - 2) + 1
    cap = min(A, g - 5)
    # Each positive summand h costs at least h+3 units of core excess.
    return need + 3*((need + cap - 1)//cap)

# For g>=24, sum h alone must exceed 7*22=154. For variable A,
# A>g-5 only increases the denominator without changing the numerator.
for fixed in (6, None):
    rows = [(excess_lower(g,A), g, A) for g in range(6,24)
            for A in ([fixed] if fixed else range(1,g-4))]
    lo = min(x for x,g,A in rows)
    print("A =",fixed or "optimized","least necessary excess",lo,
          "first possible rank",1+(lo+1)//2,
          "minimizing (g,A)",[(g,A) for x,g,A in rows if x==lo])

def circulant(n, steps):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,(i+s)%n) for i in range(n) for s in steps)
    return G

G53 = circulant(21, (1,2,3))
G53.add_edges_from((i,i+10) for i in range(1,11))
G75 = circulant(25, (1,2,3,4))
G75.remove_edges_from([(0,4),(0,21)])
G75.add_edge(4,21)

for G,A,k in [(G53,2,53),(G75,6,75)]:
    n,m = len(G),G.number_of_edges()
    assert nx.is_connected(G) and nx.number_of_selfloops(G)==0 and m-n+1==k
    deg = dict(G.degree())
    g = max(deg.values())
    def bfs_credit(a):
        return F(sum(min(a,max(0,d-5)) for d in deg.values()),a+6)
    star = g-2
    assert star < bfs_credit(A) and 2*k-2==excess_lower(g,A)
    pairs = Counter(tuple(sorted((deg[i],deg[j]))) for i,j in G.edges())
    # One deterministic BFS tree per eligible root; all its diameter paths
    # miss the same number of vertices because the direct component is all of G.
    missed = Counter()
    for v in G:
        if deg[v]!=g: continue
        tree = nx.bfs_tree(G,v,sort_neighbors=sorted).to_undirected()
        q = n-1-nx.diameter(tree)
        assert q >= star and all(q >= bfs_credit(a) for a in range(1,g-4))
        missed[q] += 1
    print("rank",k,"n,m,r,D",(n,m,nx.radius(G),nx.diameter(G)),
          "degree histogram",sorted(Counter(deg.values()).items()))
    print("star",star,"credit(A=6)",bfs_credit(6),"best (credit,A)",
          max((bfs_credit(a),a) for a in range(1,g-4)),
          "missed histogram over BFS roots",sorted(missed.items()))
    print("exact R = sum count/sqrt(i*j); pairs",sorted(pairs.items()))
```
