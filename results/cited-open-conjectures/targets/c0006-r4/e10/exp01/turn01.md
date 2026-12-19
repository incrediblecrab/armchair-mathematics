```python
from collections import Counter
from functools import cache
from itertools import combinations
import numpy as np

old = [int(c) for c in "03030330300301111111422424424242"]
assert Counter(old) == {0: 7, 1: 7, 2: 6, 3: 6, 4: 6}
# 5 = marked 0 (u), 6 = marked 1 (v), 7 = x.
def red(a, b):
    if 7 in (a, b):
        return (b if a == 7 else a) in (3, 5, 6)
    if {a, b} == {5, 6}:
        return False
    return ((a % 5) - (b % 5)) % 5 in (1, 4)

R = np.array([[red(a, b) for b in range(8)] for a in range(8)])
assert (R == R.T).all() and not R.diagonal().any()

def path_counts(w):
    # D[i,j] counts traversals whose last edge has endpoints i<j.
    # An even number of vertices ends on the right, an odd number on the left.
    B = np.triu(~R[np.ix_(w, w)], 1)
    D = B.astype(np.int64)
    counts = {2: int(D.sum())}
    size = 2
    while counts[size]:
        if size % 2 == 0:
            D = B * (D.cumsum(axis=0) - D)
        else:
            D = B * (D[:, ::-1].cumsum(axis=1)[:, ::-1] - D)
        size += 1
        counts[size] = int(D.sum())
    return counts

def independent_check(w, target):
    # Choose the least vertex, then the greatest, then the new least, etc.
    @cache
    def finish(lo, hi, prev, take_left, need):
        if not need:
            return 1
        if hi - lo + 1 < need:
            return 0
        if take_left:
            return sum(finish(j+1, hi, j, False, need-1)
                       for j in range(lo, hi-need+2)
                       if not red(w[prev], w[j]))
        return sum(finish(lo, j-1, j, True, need-1)
                   for j in range(lo+need-1, hi+1)
                   if not red(w[prev], w[j]))
    n = len(w)
    paths = sum(finish(i+1, n-1, i, False, target-1)
                for i in range(n-target+1))
    edges = sum(red(a,b) for a,b in combinations(w,2))
    triangles = sum(red(a,b) and red(b,c) and red(a,c)
                    for a,b,c in combinations(w,3))
    return edges, triangles, paths

base = path_counts(old)
print("unmarked base: longest, AP14 count", max(base)-1, base.get(14,0))
longest = Counter()
best = None
ties = 0
hits = 0
for u in (i for i,t in enumerate(old) if t == 0):
    for v in (i for i,t in enumerate(old) if t == 1):
        marked = old.copy()
        marked[u], marked[v] = 5, 6
        for pos in range(len(old)+1):
            w = marked[:pos] + [7] + marked[pos:]
            counts = path_counts(w)
            length = max(counts)-1
            copies = counts.get(14,0)
            longest[length] += 1
            hits += copies == 0
            key = (copies, length)
            if best is None or key < best[0]:
                best = (key, (u+1,v+1,pos+1), w)
                ties = 1
            elif key == best[0]:
                ties += 1

key, positions, w = best
check = independent_check(w,14)
assert sum(longest.values()) == 1617 and check == (212,0,key[0])
print("tested, avoiding, longest-AP histogram:",
      sum(longest.values()), hits, sorted(longest.items()))
print("minimum (AP14 copies, longest), ties:", key, ties)
print("old u,v positions and new x position (1-based):", positions)
print("word:", "".join(map(str,w)))
print("independent (red edges, red triangles, blue AP14):", check)
```
