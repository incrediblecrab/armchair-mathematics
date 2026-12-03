```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

weights = (4, 3, 4, 3, 4, 3, 3)
triples = [tuple((i+j) % 7 for j in range(3)) for i in range(7)]
path = (0, 7, 1, 6, 2, 5, 3, 4)
orientations = (path, tuple(7-i for i in path))

def local_table(sizes):
    a, b, c = sizes
    n = sum(sizes)
    words = []
    for A in combinations(range(n), a):
        rest = sorted(set(range(n)) - set(A))
        for B in combinations(rest, b):
            w = [2]*n
            for i in A: w[i] = 0
            for i in B: w[i] = 1
            words.append(w)
    W = np.array(words, dtype=np.int8)
    for S in combinations(range(n), 8):
        for p in orientations:
            T = W[:, [S[i] for i in p]]
            W = W[~np.all(np.abs(np.diff(T, axis=1)) <= 1, axis=1)]
    red_safe = len(W)
    signatures = set()
    both_safe = 0
    for row in W.tolist():
        # The only local blue edges are 0--2. A blue perimeter is 0202 or 2020.
        ends = [i for i in row if i != 1]
        if sum(x != y for x, y in zip(ends, ends[1:])) >= 3:
            continue
        both_safe += 1
        first = tuple(sorted(range(3), key=row.index))
        last = tuple(sorted(range(3), key=row[::-1].index, reverse=True))
        signatures.add((first, last))
    print("triple", sizes, "all / red-safe / both-safe / first-last signatures:",
          len(words), red_safe, both_safe, len(signatures), flush=True)
    return signatures

tables = {}
for t in triples:
    sizes = tuple(weights[i] for i in t)
    if sizes not in tables:
        tables[sizes] = local_table(sizes)

def blue(i, j):
    return (i-j) % 7 in (2, 3, 4, 5)

# Both the first representatives and the last representatives, read from
# left to right, must themselves avoid every blue four-vertex perimeter.
orders = [p for p in permutations(range(7))
          if not any(blue(a,b) and blue(b,c) and blue(c,d) and blue(d,a)
                     for a,b,c,d in combinations(p, 4))]
print("blue-safe orders of seven distinct representatives:", len(orders))

# For each first order, intersect the sets of possible last orders as bitsets.
indices = [{v:j for j,v in enumerate(t)} for t in triples]
proj = [[tuple(idx[v] for v in p if v in idx) for idx in indices] for p in orders]
last_masks = [{} for _ in triples]
for k, projections in enumerate(proj):
    for i, q in enumerate(projections):
        last_masks[i][q] = last_masks[i].get(q, 0) | (1 << k)
compat = []
for i, t in enumerate(triples):
    sig = tables[tuple(weights[v] for v in t)]
    compat.append({f:sum(last_masks[i].get(l, 0) for ff,l in sig if ff == f)
                   for f in permutations(range(3))})

first_counts = Counter()
pairs = []
for k, projections in enumerate(proj):
    mask = (1 << len(orders)) - 1
    for i, f in enumerate(projections):
        mask &= compat[i][f]
    first_counts[orders[k][0]] += mask.bit_count()
    while mask:
        bit = mask & -mask
        pairs.append((orders[k], orders[bit.bit_length()-1]))
        mask ^= bit
print("compatible (first order,last order) pairs:", len(pairs))
print("by globally first class 0..6:", [first_counts[i] for i in range(7)])
print("first three surviving pairs:", pairs[:3])
```
