```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from collections import Counter

# Join of two independent triples and a 5-cycle. Test every vertex
# partition, including partitions that split either independent triple.
n = 11
edges = {(u, v) for u, v in combinations(range(n), 2)
         if (u // 3 != v // 3 and u < 6)
         or (u >= 6 and v - u in (1, 4))}
T = 2 * len(edges)
target = Q(9*n*n, 16)
print("n, 2m, D/n^2, target:", n, T, Q(3, 4)-Q(T, n*n), target)

scale = 10**8
def down(x): return (x.numerator * scale) // x.denominator
def up(x): return -down(-x)

@lru_cache(None)
def coefficients(s):
    k = len(s)
    if k == 1:
        return (0, 0), ((2*scale, 2*scale),), ()
    lo, hi = Q(0), Q(sum(s))
    for _ in range(70):
        mid = (lo + hi)/2
        if sum(Q(p)/(p+mid) for p in s) > 1:
            lo = mid
        else:
            hi = mid
    al = [Q(p)/(p+hi) for p in s]
    ah = [Q(p)/(p+lo) for p in s]
    dl, dh = 1-sum(x*x for x in ah), 1-sum(x*x for x in al)
    assert dl > 0
    def b(i,j):
        return ((1-ah[i])*(1-ah[j])/dh, (1-al[i])*(1-al[j])/dl)
    ic, fc = [], []
    for i in range(k):
        l,h = b(i,i)
        ic.append((down(2+4*l), up(2+4*h)))
    for i,j in combinations(range(k),2):
        l,h = b(i,j)
        fc.append((down(2-4*h), up(2-4*l)))
    return (down(lo*lo),up(hi*hi)), tuple(ic), tuple(fc)

def partitions(labels, k):
    if len(labels) == n:
        yield labels,k
    else:
        for i in range(min(4,k+1)):
            yield from partitions(labels+(i,),max(k,i+1))

hist = Counter()
best_l = best_h = 10**30
for labels,k in partitions((0,),1):
    hist[k] += 1
    sizes = [labels.count(i) for i in range(k)]
    order = sorted(range(k), key=sizes.__getitem__, reverse=True)
    s = tuple(sizes[i] for i in order)
    idx = {i:j for j,i in enumerate(order)}
    z = tuple(idx[i] for i in labels)
    I = [0]*k
    F = [[s[i]*s[j] for j in range(k)] for i in range(k)]
    for u,v in edges:
        i,j = z[u],z[v]
        if i == j: I[i] += 1
        else: F[min(i,j)][max(i,j)] -= 1
    counts = I + [F[i][j] for i,j in combinations(range(k),2)]
    base,ic,fc = coefficients(s)
    L,H = base
    for cnt,(l,h) in zip(counts,ic+fc):
        L += cnt*l
        H += cnt*h
    best_l = min(best_l,L)
    if H < best_h:
        best_h, witness = H,(z,s,counts)
print("partition counts:",sorted(hist.items()))
print("enclosure of globally best squared certificate:",
      Q(best_l,scale),Q(best_h,scale))
print("best partition (labels, sizes, I followed by F):",witness)
print("all fail:", Q(best_l,scale)>target)
```
