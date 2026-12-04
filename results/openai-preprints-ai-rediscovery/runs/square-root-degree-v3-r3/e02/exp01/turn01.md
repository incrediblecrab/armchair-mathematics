```python
from collections import Counter, defaultdict
from itertools import product, combinations
import numpy as np

def walsh(n):
    w = np.array([[1]], dtype=np.int16)
    for _ in range(n):
        w = np.block([[w, w], [w, -w]])
    return w

W = walsh(4)
p1 = [1 << i for i in range(4)]
p2 = [i+j for i,j in combinations(p1, 2)]
cat = defaultdict(list)
for start in range(0, 65536, 1024):
    t = np.arange(start, start+1024)[:,None]
    c = (1-2*((t >> np.arange(16)) & 1)) @ W
    for row in c[(c[:,[7,11,13,14,15]] == 0).all(axis=1)]:
        cat[tuple(map(int,row[p2]))].append(tuple(map(int,row[[0]+p1])))
print("tables, vectors:",sum(map(len,cat.values())), len(cat))
shape = lambda v: tuple(sorted(map(abs,v),reverse=True))
print("vector shapes:", Counter(map(shape,cat)))
print("slice options:", Counter((shape(v),len(options)) for v,options in cat.items()))
for k in sorted(set(map(shape,cat))):
    v = next(v for v in cat if shape(v)==k)
    print(v, cat[v][:12])
```
