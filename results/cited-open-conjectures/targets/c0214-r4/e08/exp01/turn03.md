```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

def diagram(part):
    return {(r, c) for r, a in enumerate(part, 1) for c in range(r, r+a)}

def check_core(lam):
    core = sorted(diagram(lam) - diagram((2,)))
    tip = (1, lam[0])
    adj = {v: {w for w in core if sum(abs(i-j) for i,j in zip(v,w)) == 1}
           for v in core}
    pred = {v: {w for w in adj[v] if w < v} for v in core}
    ideals = []
    for k in range(len(core)+1):
        for subset in combinations(core, k):
            I = frozenset(subset)
            if all(pred[v] <= I for v in I):
                ideals.append(I)
    intervals = {J-I for I in ideals for J in ideals if I < J}
    stats = Counter()
    min_slope = None
    worst_B = None
    for A in sorted(intervals, key=lambda a: (len(a), sorted(a))):
        seen = {min(A)}
        todo = list(seen)
        while todo:
            new = (adj[todo.pop()] & A) - seen
            seen.update(new)
            todo.extend(new)
        connected = seen == A
        n = len(A)
        tip_here = tip in A
        # F(u) is the polynomial for the endpoint-refined count at a=u+1,
        # specialized to t=0. Evaluate at n points, independently via
        # linear extensions with row-major tie breaking.
        F = [0]*n
        desc = Counter()
        def extensions(remaining, pi):
            if remaining:
                for v in remaining:
                    if not (pred[v] & remaining):
                        extensions(remaining-{v}, pi+(v,))
                return
            drops = [pi[i] > pi[i+1] for i in range(n-1)]
            desc[sum(drops)] += 1
            if tip_here and connected:
                p = pi.index(tip)
                q = n-1-p
                left, right = sum(drops[:p]), sum(drops[p:])
                for u in range(n):
                    F[u] += (-1)**q * comb(u+p-left,p) * comb(u+right,q)
        extensions(A, ())
        slope = sum(Fraction((-1)**d * count, n*comb(n-1,d))
                    for d,count in desc.items())
        if not connected:
            assert slope == 0
            stats["disconnected_zero"] += 1
            continue
        assert slope > 0, (lam, A, slope)
        stats["connected_positive"] += 1
        min_slope = slope if min_slope is None else min(slope, min_slope)
        if not tip_here:
            continue
        alpha = []
        while F:
            alpha.append(F[0])
            F = [b-a for a,b in zip(F,F[1:])]
        B = [sum((-1)**k * alpha[k] * comb(n-1-k,i) for k in range(n-i))
             for i in range(n)]
        assert sum(Fraction(b,n*comb(n-1,i)) for i,b in enumerate(B)) == slope
        assert min(B) >= 0 and max(B) > 0, (lam, sorted(A), B)
        stats["connected_tip_densities"] += 1
        stats["positive_density_coefficients"] += sum(b>0 for b in B)
        stats["zero_density_coefficients"] += B.count(0)
        if len(A) == len(core):
            print("full core", lam, "extension descent counts", sorted(desc.items()), "B", B)
    print("ideals",len(ideals), "distinct nonempty convex subsets",len(intervals),
          "counts",dict(stats), "minimum connected slope",min_slope)

for lam in [(4,3,1), (5,4,2,1)]:
    check_core(lam)
```
