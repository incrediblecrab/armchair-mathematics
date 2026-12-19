```python
from itertools import product
from collections import Counter
import shutil

faces = [tuple(map(int, f)) for f in "019 089 126 167 179 236 345 356 789".split()]
marked = [f for f in faces if f not in [(0,8,9), (7,8,9)]]
nbr = [set() for _ in range(10 + len(marked))]
for a,b,c in faces:
    for x,y in [(a,b),(b,c),(c,a)]:
        nbr[x].add(y)
        nbr[y].add(x)
for g,f in enumerate(marked, 10):
    for v in f:
        nbr[g].add(v)
        nbr[v].add(g)

words = Counter()
for tail in product(range(4), repeat=6):
    w = (0,1) + tail  # 019 has a degree-three guard, so 0 and 1 differ.
    if any(w[i] > 1 + max(w[:i]) for i in range(1,8)):
        continue
    for private in product(range(4), repeat=2):
        c = list(w + private)
        if any(len({c[v] for v in f}) != 3 for f in marked):
            continue
        # Private vertex 8 has no incident guard and gains no right neighbor.
        if len({c[v] for v in nbr[8]}) < min(3,len(nbr[8])):
            continue
        c.extend(6 - sum(c[v] for v in f) for f in marked)
        assert all(len({c[u] for u in ns}) >= min(3,len(ns)) for ns in nbr)
        assert all(len({c[u] for u in nbr[v]}) >= 3 for v in range(8))
        words[w] += 1

print("left words:", len(words), "normalized core witnesses:", sum(words.values()))
print(" ".join("".join(map(str,w)) for w in sorted(words)))
print("local tools:", {k: shutil.which(k) for k in ("plantri","c++","g++","clang++")})
```
