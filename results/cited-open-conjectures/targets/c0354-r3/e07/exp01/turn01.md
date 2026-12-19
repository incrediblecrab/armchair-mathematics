```python
from math import comb
from fractions import Fraction
from functools import cache
from bisect import bisect_left
from itertools import accumulate

@cache
def layers(d):
    return tuple(accumulate(comb(d, j) for j in range(d + 1)))

@cache
def shadow(d, k, m, r):
    # Upper r-shadow of the first m lexicographic k-sets.
    if not m or k + r > d:
        return 0
    if not r:
        return m
    if m == comb(d, k):
        return comb(d, k + r)
    first = comb(d - 1, k - 1)
    if m <= first:
        return shadow(d - 1, k - 1, m, r)
    return comb(d - 1, k + r - 1) + shadow(d - 1, k, m - first, r)

@cache
def neighborhood(d, s, r):
    if not s:
        return 0
    levels = layers(d)
    k = bisect_left(levels, s)
    m = s - (levels[k - 1] if k else 0)
    j = min(d, k + r - 1)
    return (levels[j] if j >= 0 else 0) + shadow(d, k, m, r)

# Check the recursion against actual Hamming balls, including layer boundaries.
for d in range(1, 7):
    cube = sorted(range(1 << d), key=lambda x: (
        x.bit_count(), tuple(i for i in range(d) if x >> i & 1)))
    for r in range(6):
        seen = set()
        assert neighborhood(d, 0, r) == 0
        for s, x in enumerate(cube, 1):
            seen.update(y for y in cube if (x ^ y).bit_count() <= r)
            assert neighborhood(d, s, r) == len(seen)

D = 28
Q = 1 << D
S = layers(D)[11]
T = tuple(a for a in range(256) if a.bit_count() <= 3)
P = len(T) * S

def oneblock(m, t):
    d = m - (m - t) % 2
    return (1 << (m - d)) * layers(d)[(d - t) // 2]

products = {m: oneblock(m, 2) * oneblock(36 - m, 6) for m in range(2, 31)}
assert max(products.values()) == P
print("Benchmark:", len(T), S, P, "maximizing splits:",
      [m for m, z in products.items() if z == P])

@cache
def cap(j, s):
    return Q - neighborhood(D, s, 5 - j)

def selfcap(j):
    lo, hi = 0, Q
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid <= cap(j, mid):
            lo = mid
        else:
            hi = mid - 1
    return lo

U = [selfcap(j) for j in range(4)]
print("Self-pair caps by omission rank:", U)
assert U[0] == S and cap(0, S) == S and cap(0, S + 1) < S
J = [[(a & b).bit_count() for b in T] for a in T]

def verify(v):
    assert all(v[b] <= cap(J[a][b], v[a])
               for a in range(len(T)) for b in range(len(T)))

verify([S] * len(T))

# Grid probe: pin one enlarged trace, or enlarge an intersecting support
# defined by a threshold on a fixed left core. Propagate all forced losses.
supports = {(T.index((1 << k) - 1),) for k in (1, 2, 3)}
for h in range(1, 6):
    for k in range(1, min(3, h) + 1):
        if 2 * k > h:
            supports.add(tuple(i for i, a in enumerate(T)
                               if (a & ((1 << h) - 1)).bit_count() >= k))
grid = {S + 1, *U}
for k in (12, 13):
    grid.update(layers(D)[k - 1] + comb(D - j, k - j) for j in range(k + 1))
grid = sorted(s for s in grid if S < s <= U[3])
best = None
tried = 0
for H in sorted(supports):
    jmin = [min(J[a][b] for a in H) for b in range(len(T))]
    for s in grid:
        if any(s > cap(jmin[a], s) for a in H):
            continue
        v = [min(S, cap(j, s)) for j in jmin]
        for a in H:
            v[a] = s
        verify(v)
        tried += 1
        record = (sum(v), s, tuple(T[a] for a in H))
        if best is None or record[0] > best[0]:
            best = record
print("Feasible enlarged grid probes:", tried, "best (total, size, high masks):", best)

# All-integer certificate, not a grid argument.
# An excess x forces at least loss(x) deletions in EVERY disjoint trace.
def loss(x):
    return S - cap(0, S + x)

M = U[3] - S
R = Fraction(loss(M), M)
todo = [(1, M)]
leaves = splits = 0
while todo:
    l, h = todo.pop()
    # Monotonicity certifies loss(x) >= R*x throughout this interval.
    if loss(l) * R.denominator >= h * R.numerator:
        leaves += 1
        continue
    assert l < h, ("failed scalar bound", l, loss(l), R)
    m = (l + h) // 2
    todo.extend(((l, m), (m + 1, h)))
    splits += 1
print("Full excess interval, endpoint loss, sharp loss/excess:", M, loss(M), R)
print("Integer interval certificate: splits, certified leaves:", splits, leaves)

# At any positive excess threshold, the high omissions are intersecting
# because cap(0,S+1)<S. Certify the disjoint-neighbor expansion of every
# such threshold set on each omission rank by averaging over cyclic orders.
# In each order look just at the eight cyclic k-arcs; enumerate every support.
expansion = []
for k in (1, 2, 3):
    arcs = [sum(1 << ((i + j) % 8) for j in range(k)) for i in range(8)]
    dis = [sum(1 << j for j, b in enumerate(arcs) if not a & b) for a in arcs]
    ratios = []
    for mask in range(1, 256):
        nb = 0
        for i in range(8):
            if mask >> i & 1:
                nb |= dis[i]
        if not nb & mask:
            ratios.append(Fraction(nb.bit_count(), mask.bit_count()))
    expansion.append(min(ratios))
    print("Omission rank, intersecting nonempty arc supports, min expansion:",
          k, len(ratios), min(ratios))

# Averaging over cyclic orders gives the same expansion lower bound on
# all k-sets: each k-set has the same probability of appearing as an arc.
# Sum over ranks and over integer excess thresholds. Each deficient trace
# is charged according to its maximum disjoint excess, never their sum.
factor = min(expansion) * R
assert factor > 1
print("Total deficit / total excess lower bound:", factor)
print("Exact maximum across all integer section sizes:", P)
```
