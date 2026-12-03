```python
from itertools import permutations, combinations
from collections import Counter
import hashlib
import numpy as np

n = 6
edges = list(combinations(range(n), 2))
idx = {e:i for i,e in enumerate(edges)}
perms = list(permutations(range(n)))
powers = [3**i for i in range(len(edges))]
tables = []
for base in (0, 5, 10):
    tab = np.zeros((243, 720), dtype=np.int32)
    for j in range(5):
        a,b = edges[base+j]
        for col,p in enumerate(perms):
            i = idx[tuple(sorted((p[a], p[b])))]
            for d in (1, 2):
                newd = d if p[a] < p[b] else 3-d
                tab[d*3**j:(d+1)*3**j, col] = tab[:3**j,col] + newd*powers[i]
    tables.append(tab)

tot = 3**15
seen = np.zeros(tot, dtype=np.bool_)
counts = Counter()
strata = Counter()
survive = {1:[], 2:[]}
bc = int.bit_count

def tally(key, orbit_size):
    counts[key, "classes"] += 1
    counts[key, "labeled"] += orbit_size

for c in range(tot):
    if seen[c]:
        continue
    orbit = tables[0][c % 243] + tables[1][c//243 % 243] + tables[2][c//59049]
    assert int(orbit.min()) == c
    stab = int(np.count_nonzero(orbit == c))
    assert 720 % stab == 0
    size = 720//stab
    seen[orbit] = True
    tally("all",size)
    rows = [0]*n
    for (a,b),pow3 in zip(edges,powers):
        d = (c//pow3)%3
        if d == 1: rows[a] |= 1<<b
        if d == 2: rows[b] |= 1<<a
    ds = list(map(bc,rows))
    for k in (1,2):
        if min(ds) < k: continue
        L = sum(1<<t for t in range(n) if ds[t] == k)
        witness = []
        for t in range(n):
            if not (L >> t & 1): continue
            two = 0
            for u in range(n):
                if rows[t] >> u & 1:
                    two |= rows[u]
            T = two & ~(rows[t] | 1<<t)
            if bc(T & L) >= k + bc(rows[t] & ~L):
                witness.append(t)
        status = "reject" if witness else "keep"
        tally((k,status),size)
        strata[k,bc(L),status] += 1
        if not witness: survive[k].append(c)

assert seen.all() and counts["all","labeled"] == tot
print("all:",counts["all","classes"],counts["all","labeled"])
for k in (1,2):
    print("k",k,[(s,counts[(k,s),"classes"],counts[(k,s),"labeled"]) for s in ("reject","keep")])
    print("tight count, reject, keep:",[(l,strata[k,l,"reject"],strata[k,l,"keep"]) for l in range(7)])
    ids = survive[k]
    print("survivor IDs (ascending least ternary encodings), length / first 12 / last / sha256 of newline-terminated decimal IDs:")
    print(len(ids),ids[:12],ids[-1:] or None,hashlib.sha256("".join(f"{i}\n" for i in ids).encode()).hexdigest())
```
