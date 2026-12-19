```python
from itertools import combinations

k = 4
R = (9, 11, 13, 10, 12, 14, 8)
L = (2, 4, 6, 1, 3, 5, 7)
stages = (3 * R + R[:-1], (7, 8), 3 * L + L[:-1])

w = list(range(1, 16))
counts = [0] * (len(w) - 1)
for stage in stages:
    for i in stage:
        counts[i - 1] += 1
        w[i - 1], w[i] = w[i], w[i - 1]
    print("after stage:", tuple(w))

def inversions(p):
    return [(a, b) for a, b in combinations(p, 2) if a > b]

deleted = w[8]
entries = w[:8] + w[9:]
rank = {x: i for i, x in enumerate(sorted(entries), 1)}
pattern = tuple(rank[x] for x in entries)

length = sum(map(len, stages))
inv_w = inversions(w)
inv_pattern = len(inversions(pattern))
capacity = k * (len(pattern) - 1)

print("word length:", length, "generator counts:", counts, "inv(w):", len(inv_w))
print("deleted:", deleted, "lost inversions:", [pair for pair in inv_w if deleted in pair])
print("standardised pattern:", pattern, "inversions:", inv_pattern, "capacity:", capacity)
print("refutes:", length == len(inv_w) and max(counts) <= k and inv_pattern > capacity)
```
