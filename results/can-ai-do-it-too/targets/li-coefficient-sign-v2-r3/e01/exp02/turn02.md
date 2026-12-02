```python
from collections import Counter
from itertools import accumulate
from math import comb

# Path 0--1--...--19, with extra edges (8,20), (8,21), (9,22).
# Classify cuts by a = number of extra leaves cut at 8, b = number cut at 9.
# The remaining connected blocks are intervals of a weighted path.
counts = Counter()
for a in range(3):
    for b in range(2):
        weights = [1]*8 + [3-a, 2-b] + [1]*10
        cuts = [0, *accumulate(weights)]
        if (a, b) == (0, 0):
            D = cuts
        hist = {0: Counter({(): 1})}
        for i, t in enumerate(cuts[1:], 1):
            hist[t] = Counter()
            for s in cuts[:i]:
                for p, ways in hist[s].items():
                    hist[t][tuple(sorted((*p, t-s)))] += ways
        for p, ways in hist[cuts[-1]].items():
            counts[(1,)*(a+b) + p] += comb(2, a)*ways

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

types = list(partitions(23))
ns = [p for p in types if p[0] >= 2]
assert sum(counts.values()) == 2**22
print("All types tested, missing:", len(types), [p for p in types if counts[p] == 0])
print("Nonsingleton types realized/tested:", sum(counts[p] > 0 for p in ns), len(ns))
print("b_(3,2^10):", counts[(2,)*10 + (3,)])

# Theorem 4.1: one odd block d >= 3 and j even blocks contribute
# (-1)^(10-j) * 2^j * d = (-2)^j * d per connected partition.
terms = [0]*11
for p in ns:
    odd = [d for d in p if d % 2]
    if len(odd) == 1:
        j = len(p)-1
        terms[j] += counts[p] * (-2)**j * odd[0]
print("Contributions by number of even blocks:", terms)
print("Coefficient:", sum(terms))

# Independent last-block recurrence on allowed cuts, without type counts.
E, W = Counter({0: 1}), Counter()
for i, t in enumerate(D[1:], 1):
    for s in D[:i]:
        d = t-s
        if d % 2 == 0:
            E[t] -= 2*E[s]
            W[t] -= 2*W[s]
        elif d >= 3:
            W[t] += d*E[s]
print("Forbidden prefixes:", sorted(set(range(24)) - set(D)))
print("W(D):", W[23])
assert W[23] == sum(terms)
```
