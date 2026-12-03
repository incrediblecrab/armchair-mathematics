```python
from collections import Counter
from itertools import combinations, product
import numpy as np

def subset_states(points, n):
    states = [(0, 0, 0)]
    for x, y in points:
        states += [(k + 1, (s + x) % n, (t + y) % n) for k, s, t in states]
    return states

# At n=8 the three short lengths must all be 3. Two such fibers in
# the same (height, horizontal parity) class overlap, so cannot give 17 points.
odd_classes = list(product((1, 3, 5, 7), range(2)))
L = (4, 4, 3, 3, 3)
profiles = [(k, sum(a * (b - a) for a, b in zip(k, L)))
            for k in product(*(range(b + 1) for b in L)) if sum(k) == 8]
for distinct in (True, False):
    nsets = nclasses = uncovered = 0
    min_wide = min_count = 10**9
    max_count = 0
    worst = None
    for h in (2, 6):
        base = [(2*j, 0) for j in range(4)] + [(1+2*j, h) for j in range(4)]
        full = Counter(subset_states(base, 8))
        for cls in combinations(odd_classes, 3):
            if (len({y for y, e in cls}) == 3) != distinct:
                continue
            ys = (0, h, *(y for y, e in cls))
            es = (0, 1, *(e for y, e in cls))
            nw = sum(w >= 3 and sum(a*b for a,b in zip(k,ys)) % 8 == 0
                     and sum(a*b for a,b in zip(k,es)) % 2 == 0 for k,w in profiles)
            nclasses += 1
            min_wide = min(min_wide, nw)
            uncovered += (nw == 0)
            for shifts in product(range(4), repeat=3):
                starts = tuple(e + 2*s for (_,e),s in zip(cls, shifts))
                odds = [((c + 2*j) % 8, y)
                        for (y,_),c in zip(cls,starts) for j in range(3)]
                assert len(set(base + odds)) == 17
                count = sum(full[8-k, (-x) % 8, (-y) % 8]
                            for k,x,y in subset_states(odds, 8))
                nsets += 1
                max_count = max(max_count, count)
                if count < min_count:
                    min_count, worst = count, (ys, (0,1,*starts))
    print("n=8 distinct_odd_heights", distinct, "classes", nclasses,
          "classes_without_wide_profile", uncovered, "min_wide_profiles", min_wide,
          "sets", nsets, "zero_sum_count_range", (min_count,max_count),
          "min_attained_at_(heights,starts)", worst)

# For n=2p try witnesses using only the four equal-length fibers, taking
# k_i=2*t_i. This makes both coordinate sums even for every choice of starts.
# Normalize their heights mod p to (0,1,u,v) by translation and scaling.
# Since sum(t)=p these operations preserve the height test. Swapping the
# last two equal-length fibers allows u<v. The fifth height is unrestricted.
for p in (5,7,11,13,17,19,23,29,31):
    pairs = list(combinations(range(2,p), 2))
    u,v = np.array(pairs, dtype=np.int64).T
    missed = 0
    least_hits = least_best_w = 10**9
    first_miss = None
    for r in range(1, (p-1)//4 + 1):
        ell = p-r
        a = ell//2
        hits = np.zeros(len(u), dtype=np.int64)
        best = np.full(len(u), -1, dtype=np.int64)
        for t2,t3 in product(range(a+1), repeat=2):
            t1 = (-u*t2-v*t3) % p
            t0 = p-t1-t2-t3
            ok = (t1 <= a) & (t0 >= 0) & (t0 <= a)
            w = sum(2*t*(ell-2*t) for t in (t0,t1,t2,t3))
            hits += ok & (w >= p-1)
            best = np.maximum(best, np.where(ok,w,-1))
        missed += int(np.count_nonzero(hits == 0))
        if first_miss is None and np.any(hits == 0):
            first_miss = (r, pairs[int(np.flatnonzero(hits == 0)[0])])
        least_hits = min(least_hits, int(hits.min()))
        least_best_w = min(least_best_w, int(best.min()))
    print("p", p, "normalized_(r,u,v)", len(u)*((p-1)//4),
          "uncovered", missed, "min_wide_profiles", least_hits,
          "min_best_W", least_best_w, "first_uncovered", first_miss)
```
