```python
from collections import Counter
from functools import cache
from itertools import combinations
import networkx as nx

# Check sharpness of the six-set exclusion on a connected tight graph,
# retaining the cubic-degree and distance conditions from the core search.
G = nx.empty_graph(32)
block = [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,2),(1,6),(6,7),(7,3)]
for off in (0,8,16,24):
    G.add_edges_from((off+x,off+y) for x,y in block)
G.add_edges_from([(7,12),(15,20),(23,28)])
assert nx.is_connected(G) and nx.check_planarity(G)[0]
assert max(dict(G.degree()).values()) == 3 and not any(nx.triangles(G).values())

n = len(G)
full = (1 << n)-1
A = tuple(sum(1 << j for j in G[i]) for i in range(n))
C = tuple(x | (1 << i) for i,x in enumerate(A))

@cache
def alpha(p):
    if not p:
        return 0
    z = p & -p
    i = z.bit_length()-1
    return max(alpha(p ^ z), 1+alpha(p & ~C[i]))

assert alpha(full) == 12
cubic = [i for i in G if G.degree(i) == 3]
project = {}
for i,j,k in combinations(cubic,3):
    if A[i] & ((1<<j)|(1<<k)) or A[j] & (1<<k):
        continue
    project[i,j,k] = 3+alpha(full & ~(C[i]|C[j]|C[k]))

hist = Counter()
best = {}
for S in combinations(cubic,6):
    s = sum(1<<i for i in S)
    degrees = [(A[i]&s).bit_count() for i in S]
    if max(degrees)>1:
        continue
    if any(not (A[i] & (1<<j)) and C[i]&C[j] for i,j in combinations(S,2)):
        continue
    m = sum(degrees)//2
    exts = [project[t] for t in combinations(S,3) if t in project]
    e = exts.count(12)
    hist[m,e] += 1
    if m not in best or (e,S) < best[m]:
        best[m] = e,S
print("geometry-screened six-sets: matching size, count, minimum number of extendible triples",
      [(m,sum(v for (k,_),v in hist.items() if k==m),best[m][0]) for m in sorted(best)])

e,S = best[3]  # Three induced matching edges give |I intersect S| <= 3 at every size.
s = sum(1<<i for i in S)
@cache
def mw(p):
    if not p:
        return (0,0)
    z = p & -p
    i = z.bit_length()-1
    q,J = mw(p & ~C[i])
    return max(mw(p ^ z),(4+int(bool(s&z))+q,J|z))

M,I = mw(full)
witness = tuple(i for i in G if I & (1<<i))
assert len(witness)==12 and len(set(S)&set(witness))==3
assert G.subgraph(witness).number_of_edges()==0 and M==51
print("sharp boundary: S",S,"induced edges",sorted(G.subgraph(S).edges()),
      "independent triple extension sizes",
      [(t,project[t]) for t in combinations(S,3) if t in project],
      "maximizer",witness,"W",4*n+len(S),"M",M,"8M",8*M,"3W",3*(4*n+len(S)))
```
