```python
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt
from fractions import Fraction

S = 10**10

def edge_classes(a, b, ell):
    h, k = a+b, a+b+ell+1
    s, p, c, i, u, v = k, k-1, k+h-2, k+a-1, 2*h-2, h+a-1
    counts = Counter()
    def incident(copies, groups):
        for j, t in combinations_with_replacement(range(len(groups)), 2):
            d, n = groups[j]
            e, m = groups[t]
            pairs = n*(n-1)//2 if j == t else n*m
            if pairs:
                counts[tuple(sorted((d, e)))] += copies*pairs
    incident(2, [(s, 1), (p, ell), (c, a), (i, b)])
    incident(1, [(s, 2)])
    incident(2*a, [(c, 1), (u, a-1), (v, b)])
    incident(2*b, [(i, 1), (v, a)])
    return counts

def gap_interval(a, b, ell):
    h, k = a+b, a+b+ell+1
    counts = edge_classes(a, b, ell)
    rlo = sum(isqrt((S*m)**2 // (d*e)) for (d,e), m in counts.items())
    rhi = rlo + len(counts)
    # Is x/S above the largest root? Eliminate leaf, clique and
    # independent coordinates of the diagonally symmetrizable quotient.
    def above(x):
        L, U, V = x-S, x-(h+a-1)*S, x-(a+1)*S
        D = U*V - a*b*S*S
        return (L > 0 and U > 0 and D > 0 and
                ((x-k*S)*L-ell*S*S)*D >
                L*S*S*(a*V+b*U+2*a*b*S))
    lo, hi = k*S, (2*k+1)*S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if above(mid):
            hi = mid
        else:
            lo = mid
    return rlo+S-hi, rhi+S-lo

ells = [*range(1, 17), 32, 128, 512, 2048, 8192, 32768, 10**8]
results = [(gap_interval(a,b,l), (a,b,l))
           for a in range(2, 25) for b in range(2, 25) for l in ells]
results.sort()
(glo, ghi), best = results[0]
print("tuples:", len(results), "certified positive:", sum(g[0]>0 for g,_ in results))
print("least gap:", best, (Fraction(glo,S), Fraction(ghi,S)),
      "uniquely separated:", ghi < results[1][0][0])
print("edge multiplicities at (2,2,1):", sorted(edge_classes(2,2,1).items()))
for ell in (1, 16, 512, 32768, 10**8):
    print("(2,2,%d) gap interval:" % ell,
          tuple(str(Fraction(x,S)) for x in gap_interval(2,2,ell)))
```
