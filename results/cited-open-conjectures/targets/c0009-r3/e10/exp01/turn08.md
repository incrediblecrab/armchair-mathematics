```python
from collections import Counter
from itertools import combinations, permutations
from math import comb
import networkx as nx

# Boundary control for the 25-vertex exclusion. Use the same literal
# traversal test, here on a proposed sharp 24-vertex coloring.
word = "010101010" + "333333" + "242424242"
blue_pairs = {"03", "04", "12", "14", "23"}
n = len(word)
B = [[i != j and "".join(sorted((word[i], word[j]))) in blue_pairs
      for j in range(n)] for i in range(n)]
r = (0,10,1,9,2,8,3,7,4,6,5)
walks = [tuple(zip(t,t[1:])) for t in (r,tuple(10-i for i in r))]
blue_tri = sum(B[i][j] and B[i][k] and B[j][k]
               for i,j,k in combinations(range(n),3))
red = [0,0]
seen = 0
for s in combinations(range(n),11):
    seen += 1
    for t,walk in enumerate(walks):
        red[t] += all(not B[s[i]][s[j]] for i,j in walk)
assert seen == comb(n,11)
print("control", n, word, "blue edges", sum(map(sum,B))//2,
      "triples", comb(n,3), "blue triangles", blue_tri,
      "eleven-sets", seen, "red counts", red, flush=True)

# Give a compact, independently regenerable description of the entire
# 25-vertex census: enumerate positive weights on its two quotient graphs.
q1 = (70,25,137,38,162,88,161,84)
q2 = (98,133,26,100,164,25,137,82)
hosts = [((18,5,10,20,9),(5,5,5,5,5))]
hosts.extend((q1,(4,5,1,6-i,i,4,4,1)) for i in range(1,6))
hosts.append((q1,(4,4,2,4,2,4,4,1)))
hosts.extend((q2,(4,5,5,5-i,i,5-j,j,1))
             for i,j in [(1,1),(1,2),(2,1),(2,2),(3,1)])
hosts.append(((76,196,19,145,44,208,35,42),(3,2,4,2,5,4,4,1)))

def graph(rows):
    g = nx.Graph()
    g.add_nodes_from(range(len(rows)))
    g.add_edges_from((i,j) for i,j in combinations(g,2) if rows[i]>>j&1)
    return g

for k,dist in [(5,{1,4}), (8,{1,4,7})]:
    Q = graph([sum(1<<j for j in range(k) if (j-i)%k in dist) for i in range(k)])
    aut = [tuple(p[i] for i in range(k))
           for p in nx.algorithms.isomorphism.GraphMatcher(Q,Q).isomorphisms_iter()]
    def canonical(w):
        return min(tuple(w[i] for i in p) for p in aut)
    expected = set()
    for rows,w in hosts:
        if len(w) != k:
            continue
        p = next(nx.algorithms.isomorphism.GraphMatcher(Q,graph(rows)).isomorphisms_iter())
        expected.add(canonical(tuple(w[p[i]] for i in range(k))))
    cliques = list(nx.find_cliques(nx.complement(Q)))
    allowed = {}
    tested = 0
    for cuts in combinations(range(1,25),k-1):
        breaks = (0,*cuts,25)
        w = tuple(b-a for a,b in zip(breaks,breaks[1:]))
        tested += 1
        if any(sum(w[i] for i in c)>10 for c in cliques):
            continue
        m = sum(w[i]*w[j] for i,j in Q.edges)
        if m>=120:
            allowed[canonical(w)] = m
    assert tested == comb(24,k-1)
    assert set(allowed) == expected
    print("quotient",k,"blue differences",sorted(dist),"positive weight vectors tested",tested,
          "automorphisms",len(aut),"admissible orbits by edges",sorted(Counter(allowed.values()).items()))
    print("canonical weights with edge counts",sorted(allowed.items()))
```
