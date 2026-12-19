```python
import os, pickle, shutil, importlib.util
from collections import Counter
from itertools import combinations
from math import comb

out = "/tmp/seven_red_profiles_4btiudf1"
for mod in ("pynauty", "igraph", "pysat", "numba"):
    print(mod, bool(importlib.util.find_spec(mod)))
for tool in ("dreadnaut", "labelg", "g++"):
    print(tool, shutil.which(tool))

for b in range(7, 13):
    R, B, P = pickle.load(open(f"{out}/b{b}.pkl","rb"))
    def possible(p):
        d, f = p
        n = sum(d)
        # Parallel classes and multiple finite monochromatic vertices are
        # cliques of the same linear space, so meet pairwise at most once.
        ks = sorted([k for k in d+f if k >= 3], reverse=True)
        return all(sum(ks[:m])-comb(m,2) <= n for m in range(1,len(ks)+1))
    pairs = [(i,int(j)) for i,js in enumerate(P) for j in js
             if possible(R[i]) and possible(B[j])]
    ir, ib = {i for i,j in pairs}, {j for i,j in pairs}
    print("b",b,"after clique union bound:",len(pairs),"used half-profiles",
          len(ir),len(ib),"blue #finite multiple vertices",
          sorted(Counter(sum(k>2 for k in B[j][1]) for j in ib).items()))
    if b >= 11:
        print("blue finite multiples and direction types:",
              sorted({(B[j][0],tuple(k for k in B[j][1] if k>2)) for j in ib})[:20])
```

