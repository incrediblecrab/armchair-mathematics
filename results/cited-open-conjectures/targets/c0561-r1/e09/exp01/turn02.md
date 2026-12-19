```python
from pathlib import Path
import pickle
from itertools import permutations
from collections import Counter
import numpy as np

work = Path("/tmp/fiber42_zofdr5c2")
with (work / "base.pkl").open("rb") as f:
    reps, flags = pickle.load(f)

# Exact joint face-consistency data. In a six-face, distinguish one
# coordinate. The two five-faces must be marginals of the SAME antichain.
# This applies both to ordinary splits and to the distinguished L/U split.
def bits(g):
    while g:
        t = g & -g
        yield t.bit_length()-1
        g -= t

per5 = np.array([[sum(1 << p[i] for i in range(5) if a >> i & 1)
                  for p in permutations(range(5))] for a in range(32)], dtype=np.uint32)
im5 = np.left_shift(np.uint32(1), per5)
cache = {}
def canon5(g):
    if g not in cache:
        v = np.zeros(120, dtype=np.uint32)
        for a in bits(g):
            v |= im5[a]
        cache[g] = int(v.min())
    return cache[g]

splits = np.zeros((len(reps),6,2), dtype=np.uint32)
for i,g in enumerate(reps):
    for j in range(6):
        lo = (1 << j)-1
        v = [0,0]
        for a in bits(g):
            v[(a >> j)&1] |= 1 << ((a & lo) | ((a >> 1) & ~lo))
        splits[i,j] = [canon5(x) for x in v]
five = sorted(set(map(int,splits.ravel())))
idx = {g:i for i,g in enumerate(five)}
sp = np.searchsorted(np.array(five,dtype=np.uint32),splits).astype(np.int16)
pairs5 = sorted(set(map(tuple,sp.reshape(-1,2).tolist())))
print("five-types, compatible ordered marginal-type pairs",len(five),len(pairs5))
print("six-state counts by |S|",
      [len({tuple(t) for t in flags[:,[a for a in range(64) if a.bit_count()==s],:3].reshape(-1,3)})
       for s in range(5)])
with (work / "faces.pkl").open("wb") as f:
    pickle.dump((five,sp,pairs5),f,protocol=5)

# Check the interpretation of both capacities on *every* six-type/S:
# the worst down-closure cell is the empty trace, and the worst
# up-closure cell is the full trace. In particular capacity >=2
# in the first direction detects a proper subset of the complement
# contained in no member, not just absence of the complement itself.
D = [sum(1 << b for b in range(64) if b&a==b) for a in range(64)]
U = [sum(1 << b for b in range(64) if b&a==a) for a in range(64)]
cells0 = [sum(1<<a for a in range(64) if not a&s) for s in range(64)]
cells1 = [sum(1<<a for a in range(64) if a&s==s) for s in range(64)]
for i,g in enumerate(reps):
    d=u=0
    for a in bits(g):
        d |= D[a]
        u |= U[a]
    assert [min(4,(c&~d).bit_count()) for c in cells0] == flags[i,:,1].tolist()
    assert [min(4,(c&~u).bit_count()) for c in cells1] == flags[i,:,2].tolist()
print("extreme-cell capacity identities checked",len(reps)*64)
```
