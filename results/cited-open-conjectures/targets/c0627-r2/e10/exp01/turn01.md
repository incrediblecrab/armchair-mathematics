```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
import numpy as np

# Profiles are in descending cap order, so the last point is eligible for deletion.
profiles = Counter()
for c in combinations_with_replacement(range(9), 12):
    if sum(c) != 76 or c.count(0) > 1:
        continue
    caps = tuple(x // 3 for x in reversed(c))
    profiles[caps] += 1
assert all(sum(2-x for x in caps[:-1]) <= (4 if caps[-1] == 0 else 5)
           for caps in profiles)
print("exact residual multiplicity multisets:", sum(profiles.values()))
print("(number of twos, ones, zeros): number of multiplicity multisets")
print({(p.count(2), p.count(1), p.count(0)): n for p,n in sorted(profiles.items())})

# First screen the cap-two part of every core, including every affine rank.
# In homogeneous barycentric coordinates the h marked affine-basis points are
# e_1,...,e_h. Encode an extra column by its NEGATIVE barycentric coordinates.
# For given extra counts their sum in this encoding is the unique pivot-count
# vector modulo 3. Every pivot has cap two, so this vector is always feasible.
def tables(h):
    pw = 3**np.arange(h, dtype=np.int32)
    ids = np.arange(3**h, dtype=np.int32)
    digits = ids[:,None] // pw % 3
    wt = digits.sum(axis=1)
    add = np.zeros((len(ids),len(ids)), dtype=np.int16)
    for j in range(h):
        add += (((digits[:,j,None] + digits[None,:,j]) % 3)*pw[j]).astype(np.int16)
    perms = np.array([digits[:,p] @ pw for p in permutations(range(h))],dtype=np.int16)
    return wt, add, perms

def extend(states, col, cap, wt, add):
    s,l = states
    synd, lens = [s], [l]
    for a in range(1,cap+1):
        synd.append(add[synd[-1],col])
        lens.append(l+a)
        n = wt[synd[-1]] + lens[-1]
        if np.any((n==3)|(n==6)|(n==12)):
            return None
    return np.concatenate(synd), np.concatenate(lens)

for h in range(1,7):
    wt, add, perms = tables(h)
    columns = np.flatnonzero(wt%3 == 2)
    root = (np.array([0],dtype=np.int16), np.array([0],dtype=np.int16))
    levels = {():root}
    counts = {h:1}
    for size in range(h+1,12):
        nxt, seen = {}, set()
        for parent,st in levels.items():
            for col in columns:
                child = tuple(sorted((*parent,int(col))))
                if child in seen:
                    continue
                new = extend(st,col,2,wt,add)
                if new is None:
                    continue
                orbit = np.sort(perms[:,child],axis=1)
                seen.update(map(tuple,orbit.tolist()))
                nxt[child] = new
        counts[size] = len(nxt)
        levels = nxt
        if not levels:
            break
    print("affine rank",h-1,"surviving cap-two cores by size",
          counts, "(basis marked as a set; remaining points unordered)", flush=True)
```
