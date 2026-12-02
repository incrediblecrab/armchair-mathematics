```python
from math import comb
from fractions import Fraction
from collections import Counter

# A strict win requires D != G and d=|D| >= 2r (use disjoint windows).
# D-D=G implies n <= 6d: there are at most three runs, and the sum
# of the lengths of the nine ordered run differences is at most 6d.
#
# It suffices to search d < 64. For r <= 6, N <= 1+(6d)^6.
# For r >= 7, take omissions with points floor(i*(w-1)/(r-1)),
# 0 <= i < r, in two adjacent disjoint windows. Their union has one
# external gap of n-2w empty sites; all other gaps have at most
# g=floor((w-2)/(r-1)) empty sites. A three-run D can avoid at most
# three gaps, so d >= 2w-3g >= 3w/2. Hence N <= 6d*2^(2d/3).
# Both bounds are <= 2^d from 64 onward (base case and growth ratios).
assert 1 + (6*64)**6 <= 2**64 and 65**6 < 2*64**6
assert (6*64)**3 <= 2**64 and 65**3 < 2*64**3

def contiguous_shape_bound(d, r):
    # For P=[0,r-1], T_P has k surviving runs, total length m, max L.
    # All self-run differences are in one interval of length 2L-1.
    # The k(k-1) off-diagonal differences have total length
    # 2(k-1)m-k(k-1). Here m <= d-k(r-1) and L <= m-k+1.
    bounds = []
    for k in range(1, 4):
        if k*r <= d:
            m = d-k*(r-1)
            bounds.append(2*(m-k+1)-1 + 2*(k-1)*m-k*(k-1))
    return max(bounds)

def cover_cost(n, points):
    a = sorted(set(points))
    gaps = sorted(((y-x-1) % n for x, y in zip(a, a[1:]+a[:1])), reverse=True)
    return n-sum(gaps[:3])

survivors = []
stats = Counter()
best = (Fraction(0), ())
for d in range(4, 64):
    for r in range(2, d//2+1):
        upper = contiguous_shape_bound(d, r)
        for n in range(max(d+1, 2*(r+1)), upper+1):
            for w in range(r+1, n//2+1):
                N = 1+n*sum(comb(w-1,j) for j in range(r))
                best = max(best, (Fraction(N, 1 << d), (n,w,r,d,N)))
                if N <= 1 << d:
                    continue
                stats["strict after contiguous-shape bound"] += 1
                rejected = False
                for span in {w-1, min(w-1, n*(r-1)//(2*r))}:
                    P = [i*span//(r-1) for i in range(r)]
                    for shift in {w, n//2}:
                        if cover_cost(n, P+[x+shift for x in P]) > d:
                            rejected = True
                            break
                    if rejected:
                        break
                if rejected:
                    stats["excluded by explicit two omissions"] += 1
                else:
                    survivors.append((n,w,r,d,N))

print("counts:", dict(stats))
print("largest relaxed ratio and (n,w,r,d,N):", best)
print("remaining parameter tuples:", len(survivors))
print("remaining by r:", sorted(Counter(t[2] for t in survivors).items()))
print("first 20:", survivors[:20])
```
