```python
from itertools import combinations, combinations_with_replacement
from math import comb

def pair(i, j):
    return (1 << (i - 1)) | (1 << (j - 1))

def safe(r, a, b):
    # Outside both closed cop neighborhoods: meets each cop but equals neither.
    return r != a and r != b and bool(r & a) and bool(r & b)

edge = (pair(1, 2), pair(3, 4))
witness = edge + (pair(1, 5), pair(2, 3), pair(1, 4))
assert all(bool(x & y) == (j > i + 1)
           for i, x in enumerate(witness) for j, y in enumerate(witness) if i < j)

print("n | vertices | ordered P5 | ordered P6 | min safe starts vs 2 | "
      "min safe nonpass replies vs 2 | uncovered by 12,34,56")
for n in range(7, 13):
    V = [pair(i, j) for i, j in combinations(range(1, n + 1), 2)]

    # Every ordered first edge is equivalent to (12,34). At n=12 this
    # search covers every possible six-pair pattern, even for larger n.
    paths = [edge]
    counts = {}
    for length in range(3, 7):
        paths = [p + (x,) for p in paths for x in V
                 if x not in p and not (x & p[-1]) and all(x & y for y in p[:-1])]
        counts[length] = len(paths) * len(V) * comb(n - 2, 2)

    placements = list(combinations_with_replacement(V, 2))
    starts = min(sum(safe(r, a, b) for r in V) for a, b in placements)

    # After a safe start neither cop can land on R. Check even arbitrary
    # new placements avoiding R, a superset of their legal moves.
    # R,a,b use <=6 labels, so the n=7 certificate lifts to every n>=7.
    R = pair(1, 2)
    replies = min(sum(safe(s, a, b) for s in V if not (s & R))
                  for a, b in placements if R != a and R != b)

    cops = edge + (pair(5, 6),)
    uncovered = sum(all(r != c and (r & c) for c in cops) for r in V)
    print(n, len(V), counts[5], counts[6], starts, replies, uncovered, sep=" | ")
```
