```python
from collections import Counter
from itertools import accumulate

# Path 0--1--...--19, with extra edges (8,20), (8,21), (9,22).
# In a partition without singletons, none of the three extra edges can be cut.
weights = [1] * 8 + [3, 2] + [1] * 10
ends = tuple(accumulate(weights))
n = ends[-1]
b = Counter()

# Each increasing sequence of boundaries describes exactly one connected partition.
def enumerate_cuts(start, sizes):
    if start == n:
        b[tuple(sorted(sizes))] += 1
        return
    for end in ends:
        if end >= start + 2:
            enumerate_cuts(end, sizes + (end - start,))

enumerate_cuts(0, ())

def partitions(total, minimum=2):
    if not total:
        yield ()
    for x in range(minimum, total + 1):
        for rest in partitions(total - x, x):
            yield (x,) + rest

expected = set(partitions(n))
print("forbidden boundaries:", sorted(set(range(1, n)) - set(ends)))
print("no-singleton types realized / expected:", len(b), len(expected))
print("missing:", sorted(expected - b.keys()))

# Theorem 4.1: each cut with r even blocks and one odd block of size q >= 3
# contributes (-1)^(10-r) * 2^r * q. No omitted singleton cut contributes.
W = [0] * 11
for sizes, count in b.items():
    odds = [x for x in sizes if x % 2]
    if len(odds) == 1:
        W[len(sizes) - 1] += odds[0] * count
terms = [(-2)**r * w for r, w in enumerate(W)]  # k = 10 is even
print("W by number of even blocks:", W)
print("signed terms:", terms)
print("b_(3,2^10):", b[(2,) * 10 + (3,)])
print("coefficient:", sum(terms))
```
