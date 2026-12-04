```python
from itertools import combinations
from collections import Counter
import numpy as np

def pair_words(lo, hi):
    n = lo + hi
    words = []
    for h in combinations(range(n), hi):
        w = [0] * n
        for i in h:
            w[i] = 1
        # The H's of any prefix and the L's of its complement form a red clique.
        excess = 0
        for bit in w:
            excess += 2 * bit - 1
            if lo + excess > 9:
                break
        else:
            words.append(w)
    return np.array(words, dtype=np.uint8)

def forced_red(w, p, q):
    return w[:, min(p,q)] >= w[:, max(p,q)]

def longest(w, k):
    n = w.shape[1]
    order = list(range(k,n)) + list(range(k))
    # left[i], right[i]: best path starting at the respective endpoint
    # of the previous-width interval whose first position is i.
    left = np.ones((n,len(w)), dtype=np.uint8)
    right = left.copy()
    for gap in range(1,n):
        red = np.stack([forced_red(w, p, q)
                        for p,q in zip(order, order[gap:])])
        left, right = (np.maximum(left[:-1], 1 + red * right[1:]),
                       np.maximum(right[1:], 1 + red * left[:-1]))
    return np.maximum(left[0], right[0])

def direct(w, k):
    order = list(range(k,len(w))) + list(range(k))
    for ss in combinations(order, 10):
        for s in (ss, ss[::-1]):
            p = [s[t//2] if t % 2 == 0 else s[-1-t//2] for t in range(10)]
            if all(w[min(i,j)] >= w[max(i,j)] for i,j in zip(p,p[1:])):
                return True
    return False

for lo, hi in [(9,9),(9,8),(8,9)]:
    w = pair_words(lo,hi)
    n = lo+hi
    counts, surviving_cuts = [], np.zeros(len(w), dtype=int)
    maxlens, inversion_counts = Counter(), Counter()
    inversions = sum(w[:,i].astype(int)*(1-w[:,j])
                     for i in range(n) for j in range(i+1,n))
    for k in range(n+1):
        # Linear order: neighbors k..n-1, blue anchor, neighbors 0..k-1.
        # The anchor itself cannot lie on a forced red path on this core.
        lengths = longest(w,k)
        ok = lengths < 10
        counts.append(int(ok.sum()))
        surviving_cuts += ok
        maxlens.update(map(int,lengths))
        inversion_counts.update(map(int,inversions[ok]))
        if k in (0,n//2,n):
            for idx in (0,len(w)//3,len(w)-1):
                assert bool(lengths[idx]>=10) == direct(w[idx],k)
    print(f"L={lo} H={hi}: {len(w)} clique-compatible words", flush=True)
    print("surviving word-cut pairs by cut:", counts, "total:", sum(counts))
    print("number of words by how many cuts survive:", sorted(Counter(surviving_cuts.tolist()).items()))
    print("word-cut pairs by longest forced reflective red path:", sorted(maxlens.items()))
    print("max H-before-L edges among survivors:", max(inversion_counts),
          "pairs attaining it:", inversion_counts[max(inversion_counts)], flush=True)
```
