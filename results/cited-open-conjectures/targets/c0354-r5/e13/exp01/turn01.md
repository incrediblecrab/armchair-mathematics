```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import Counter
import networkx as nx

b = (2, 5, 7, 2)
cells = list(product(*(range(m + 1) for m in b)))
seeds = ((2, 5, 0, 0), (2, 0, 7, 0))

def minima(x, y):
    z = [i + j - m for i, j, m in zip(x, y, b)]
    return sum(max(t, 0) for t in z), sum(max(-t, 0) for t in z)

def ok(x, y):
    return min(minima(x, y)) >= 2

def weight(x):
    return prod(comb(m, i) for m, i in zip(b, x))

def katona_count(m):
    a = m - (m % 2)
    return 2**(m-a) * sum(comb(a, i) for i in range((a-2)//2 + 1))

splits = [katona_count(m)*katona_count(16-m) for m in range(2, 15)]
print("product sizes for |X|=2,...,14:", splits, flush=True)

surv = [x for x in cells if all(ok(x, s) for s in seeds)]
whole = [x for x in surv if ok(x, x)]
print("all / seed-compatible / whole-cell eligible:", len(cells), len(surv), len(whole), flush=True)

# A primal obstruction to *any* upper certificate using only averaged
# literal conflict cliques: try half occupancy on three central ranks.
hist = Counter()
for x in surv:
    hist[sum(x)] += weight(x)
core = [x for x in surv if 7 <= sum(x) <= 9]
# For a conflicting pair of ranks r,t, one of the common-one and
# common-zero counts is <=1. Either condition gives a distance bound.
D = min(min(r+t-2, 30-r-t) for r in range(7, 10) for t in range(7, 10))
assert 3*D > 2*sum(b)  # sum of three binary pair distances is at most 2n
assert all(weight(s) == 1 and s in core for s in seeds)
twice_objective = sum(weight(x) for x in core) + len(seeds)
print("literal counts by central rank:", [(r, hist[r]) for r in (7,8,9)],
      "conflict distance lower bound:", D,
      "twice clique-LP feasible objective:", twice_objective, flush=True)

# Integer weighted maximum clique on the compatibility graph. Seeds are
# universal here and have positive weight, hence occur in every optimum.
G = nx.Graph()
for x in whole:
    G.add_node(x, weight=weight(x))
for i, x in enumerate(whole):
    G.add_edges_from((x, y) for y in whole[:i] if ok(x, y))
win, value = nx.max_weight_clique(G, weight="weight")
assert set(seeds) <= set(win)
assert all(ok(x, y) for x, y in combinations_with_replacement(win, 2))
assert value == sum(map(weight, win))
print("whole-cell optimum / deficit / number of cells:", value, max(splits)-value, len(win))
print("winning cell IDs (zero-based lex order over ALL 432 cells):", sorted(cells.index(x) for x in win))
```
