```python
from itertools import product, combinations
from collections import Counter
from pathlib import Path
from time import monotonic
import subprocess

# Eliminate every root-triangle lobe, at any order. Keep the two outer
# edges fixed. On the triangle, allow only retaining a color or changing
# it to ordinary. Such changes introduce no new induced-color conflict,
# and every edge incident to a triangle vertex is in the five-edge list.
for shared in (False, True):
    E = [(0,1),(0,2),(1,2),(1,3),(2,3 if shared else 4)]
    pairs = list(combinations(range(5), 2))
    adjacent = {(i,j) for i,j in pairs if set(E[i]) & set(E[j])}
    near = adjacent | {(i,j) for i,j in pairs
                       if any(set(e)&set(E[i]) and set(e)&set(E[j]) for e in E)}
    def valid(w):
        return all(w[i] != w[j] or
                   ((i,j) not in adjacent and (w[i]<2 or (i,j) not in near))
                   for i,j in pairs)
    hist = Counter()
    for w in product(range(6), repeat=5):
        if not valid(w):
            continue
        best = min(len(set(v[0:5])-{0,1})
                   for t in product(*(sorted({0,1,c}) for c in w[:3]))
                   if valid(v := t+w[3:]))
        hist[best] += 1
        assert best <= 3
    print("root triangle; outer endpoints", "equal" if shared else "distinct",
          "local profiles by minimum visible after safe recoloring:", sorted(hist.items()),
          flush=True)

# Resume the cycle-marked cubic-base census. Girth >=8 requires at least
# 2*(1+2+4+8)=30 vertices; girths 5,6,7 were finished in the previous run.
exe = Path("/tmp/lobe23-6ulvs1dl/lobe")
if exe.is_file():
    start = monotonic()
    for q in (3,4):
        budget = int(276-(monotonic()-start))
        if budget < 2:
            break
        r = subprocess.run([str(exe),"22",str(q),"0","1",str(budget)],
                           stdout=subprocess.PIPE,text=True,check=True,timeout=budget+8)
        print(r.stdout, end="", flush=True)
        if "CANDIDATE" in r.stdout:
            break
else:
    print("Previous executable did not persist; remaining census: n=22, girths 3 and 4.")
```
