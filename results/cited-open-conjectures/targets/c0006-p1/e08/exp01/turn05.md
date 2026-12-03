```python
from itertools import combinations, product
from collections import Counter
from math import comb

# A singleton witness for a locked cycle edge must avoid the other four
# red edges of that same cycle. This necessary test does not need the mask.
n = 27
V = range(n)
edges = list(combinations(V, 2))
idx = {e: k for k, e in enumerate(edges)}
bit = {e: 1 << k for e, k in idx.items()}
roles = ((0,6), (1,6), (1,5), (2,5), (2,4), (3,4))

def cycle(s):
    a,b,c,d,e = s
    return ((a,b), (b,c), (c,d), (d,e), (a,e))

def supports(i, j):
    # Return the other five edges of every prescribed traversal through ij.
    for p,q in roles:
        for lo,mid,hi in product(combinations(range(i), p),
                                 combinations(range(i+1,j), q-p-1),
                                 combinations(range(j+1,n), 6-q)):
            a,b,c,d,e,f,g = lo + (i,) + mid + (j,) + hi
            yield (bit[a,g] | bit[b,g] | bit[b,f] | bit[c,f] |
                   bit[c,e] | bit[d,e]) ^ bit[i,j]

subsets = list(combinations(V, 5))
masks = []
uses = [[] for _ in edges]
for t,s in enumerate(subsets):
    es = cycle(s)
    masks.append(sum(bit[e] for e in es))
    for e in es:
        uses[idx[e]].append(t)

absent = bytearray(len(subsets))
incompatible = bytearray(len(subsets))
example = None
incidences = 0
for k,(i,j) in enumerate(edges):
    count = sum(comb(i,p)*comb(j-i-1,q-p-1)*comb(n-1-j,6-q) for p,q in roles)
    incidences += count
    if not count:
        for t in uses[k]:
            absent[t] += 1
        continue
    disjoint, union, family = [], 0, []
    for h in supports(i,j):
        family.append(h)
        if not h & union:
            disjoint.append(h)
            union |= h
            if len(disjoint) == 5:
                break  # Four other cycle edges cannot hit all five supports.
    if len(disjoint) == 5:
        continue
    assert len(family) == count
    for t in uses[k]:
        m = masks[t]
        if any(not (h & m) for h in disjoint):
            continue
        if all(h & m for h in family):
            incompatible[t] += 1

assert incidences == 6 * comb(n,7)
hist = Counter((a,b) for a,b in zip(absent,incompatible))
assert sum(hist.values()) == comb(n,5)
print("Cycle rank sets passing the edge-occurrence test:",
      sum(v for (a,b),v in hist.items() if a == 0))
print("Additional sets ruled out by the other four red edges:",
      sum(v for (a,b),v in hist.items() if a == 0 and b > 0))
print("Cycle rank sets still eligible for an all-locked obstruction:", hist[0,0])

for t,s in enumerate(subsets):
    if absent[t] or not incompatible[t]:
        continue
    for e in cycle(s):
        hits = Counter(h & masks[t] for h in supports(*e))
        if hits and 0 not in hits:
            print("Example: cycle, unlocked edge (1-based):",
                  tuple(v+1 for v in s), tuple(v+1 for v in e))
            print("Other cycle edges used by each possible traversal, with counts:",
                  [(tuple((a+1,b+1) for a,b in cycle(s) if bit[a,b] & m), c)
                   for m,c in hits.items()])
            example = True
            break
    if example:
        break
print("These counts concern cycle rank sets, not surviving deletion pairs.")
```
