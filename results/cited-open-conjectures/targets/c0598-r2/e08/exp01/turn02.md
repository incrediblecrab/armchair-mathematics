```python
from itertools import combinations
from collections import Counter
import numpy as np

labels = "126 127 134 136 137 145 146 147 157 167 234 235 236 246 256 257 345 346".split()
V = list(map(frozenset, labels))
n = len(V)
A = [[u.isdisjoint(v) for v in V] for u in V]

def is_path(rows):
    if sorted(row.bit_count() for row in rows) != [1, 1, 2, 2, 2, 2]:
        return False
    seen = todo = 1
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = rows[bit.bit_length() - 1] & ~seen
        todo |= new
        seen |= new
    return seen == 63

# Each cell counts induced path vertex sets for one full cut assignment.
shape = (2,) * n
count = np.zeros(shape, dtype=np.uint16)
through = [np.zeros(shape, dtype=np.uint16) for _ in V]
local_hist = Counter()
for S in combinations(range(n), 6):
    base = [sum(1 << j for j, v in enumerate(S) if A[u][v]) for u in S]
    hits = 0
    for b in range(64):
        rows = [row ^ (63 ^ b if (b >> i) & 1 else b) for i, row in enumerate(base)]
        if not is_path(rows):
            continue
        hits += 1
        key = [slice(None)] * n
        for i, v in enumerate(S):
            key[v] = (b >> i) & 1
        key = tuple(key)
        count[key] += 1
        for v in S:
            through[v][key] += 1
    local_hist[hits] += 1

assert np.array_equal(count, np.flip(count))
hist = np.bincount(count[0].ravel().astype(np.intp))
print("Core six-sets by number of path-producing assignments out of 64:", sorted(local_hist.items()))
print("Normalized core cuts:", int(hist.sum()), "P6-free cuts:", int(hist[0]))
print("Minimum induced P6 count:", int(count[0].min()), "cuts attaining it:", int(hist[count[0].min()]))
print("Unswitched core induced P6 count:", int(count[(0,) * n]))
# A cut of a vertex-deleted core is counted four times: two choices
# for the deleted bit and two choices of complementary shore.
free_after_deletion = []
for v in range(n):
    raw = int(np.count_nonzero(count == through[v]))
    assert raw % 4 == 0
    free_after_deletion.append(raw // 4)
print("P6-free cuts modulo complement after each deletion:", dict(zip(labels, free_after_deletion)))
```
