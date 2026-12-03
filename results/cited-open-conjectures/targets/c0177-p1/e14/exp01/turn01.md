```python
from pathlib import Path
from itertools import product, permutations, combinations
from importlib.util import find_spec
from shutil import which
import networkx as nx

print("Local inputs:", [str(p) for p in sorted(Path(".").iterdir())[:100]])
print("Graph tools:", {x: which(x) for x in ("geng","nauty-geng","labelg","nauty-labelg","g++")})
print("Modules:", {x: find_spec(x) is not None for x in ("pynauty","igraph","numba","pysat")})

# Independently construct the initial signature set for the pentagonal cap.
# Vertex 5+i is a distinct placeholder for port i's future neighbour.
G = nx.cycle_graph(5)
G.add_edges_from((i,5+i) for i in range(5))
dist = dict(nx.all_pairs_shortest_path_length(G))
r = (1,1,2,3)
earlier = [[(j,dist[i][j]) for j in range(i) if dist[i][j] <= 3] for i in range(10)]
col = []
S = set()
def gen(i):
    if i == 10:
        S.add(tuple((col[j],col[j+5],int(any(col[k]==3 for k in (j,*G[j])))) for j in range(5)))
        return
    for a in range(4):
        if all(col[j]!=a or d>r[a] for j,d in earlier[i]):
            col.append(a)
            gen(i+1)
            col.pop()
gen(0)
print("Pentagon signatures:",len(S))
# Given a left signature, only swapped colour guesses need be looked up.
index = {}
for s in S:
    index.setdefault(tuple((a,b) for a,b,d in s), []).append(s)
counts = []
for pi in permutations(range(5)):
    count = 0
    for s in S:
        t = [s[j] for j in pi]
        for u in index.get(tuple((b,a) for a,b,d in t), ()):
            if all(d+e-(a==3)-(b==3)<=1 for (a,b,d),(_,_,e) in zip(t,u)):
                count += 1
    counts.append(count)
from collections import Counter
print("Zero-letter pentagon closure spectrum (colourings: bijections):",dict(sorted(Counter(counts).items())))
```

