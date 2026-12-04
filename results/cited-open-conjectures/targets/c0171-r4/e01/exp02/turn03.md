```python
from fractions import Fraction as F
from math import isqrt

# A packing consists of short cyclic chord arcs with disjoint cycle-edge sets.
# An arc of span w+1 saves w vertices when replaced by its chord. If a
# packing saves T, it leaves a core cycle of length L=n-T with parallel ears.
def coverage_bound(n, j):
    r, max_w = n // 2 - j, 2 * j
    worst = (F(0), 0)
    for L in range((n + max_w) // (max_w + 1), 2 * r):
        T = n - L
        assert L >= 3 and T > 2*j
        # Core vertices have mutual distance <r. For every core vertex x,
        # some ear must therefore have an interior vertex at distance >=r.
        # Removing the unselected chords only increases these distances.
        cover = []
        for w in range(1, max_w + 1):
            c = 0
            for x in range(L):
                da = min(x, L-x)
                b = abs(x-1)
                db = min(b, L-b)
                if any(min(da+h, db+w+1-h) >= r for h in range(1, w+1)):
                    c += 1
            cover.append(c)
        # Exact upper bound by union bound and unbounded integer knapsack.
        opt = [0]
        for t in range(1, T+1):
            opt.append(max(opt[t-w] + cover[w-1]
                           for w in range(1, min(t, max_w)+1)))
        worst = max(worst, (F(opt[T], L), T))
    assert worst[0] < 1
    return worst

Q = 10**12
def diff_sq_upper(a, b):
    if a == b:
        return F(0)
    assert a < b
    u = isqrt(Q*Q // a) + 1
    l = isqrt(Q*Q // b)
    return F((u-l)**2, Q*Q)

def weights(D):
    # Every cycle edge costs at most A. On chords charge each endpoint v
    # at most B/(d_v-2); this sums to B per chord-bearing vertex.
    A = diff_sq_upper(2, D)
    B = max(diff_sq_upper(d,e)*F((d-2)*(e-2), d+e-4)
            for d in range(3, D+1) for e in range(d, D+1))
    return A, B

def permille(x):
    return -((-x.numerator * 1000) // x.denominator)

# On 24 vertices use only the BFS degree bound Delta <= 2j+2.
for j in range(1, 7):
    A, B = weights(2*j+2)
    u = 24*(A+B)/(2*j)
    assert u < 1
    print("n=24 j", j, "S/(2j) at most", permille(u), "/1000")

for n in (48, 96):
    for j in range(1, 7):
        print("n,j", (n,j), "max core coverage ratio and T",
              coverage_bound(n, j), flush=True)

# For a linear run of ell consecutive covered cycle edges let t be the
# maximum packing saving within it. Take an inclusion-minimal interval
# cover of the run. Split it where consecutive intervals share no edge.
# In each block, ell_block <= sum(w)+1 (each overlap saves an edge).
# Odd/even intervals separately pack, so sum(w) <= 2*t_block, and
# ell_block <= 3*t_block. Block packings concatenate: ell <= 3*t.
#
# A full circular run cannot occur here: choose a longest arc of weight w.
# The union of arcs sharing an edge with it has length <= 3*w+1. All other
# arcs lie on a line and pack with the chosen arc, so their total covered
# length is <= 3*(T-w). Thus full coverage would give n <= 3*T+1 <= 37.
#
# In a run, the furthest incident chord on each side of a vertex gives
# compatible arcs whose combined saving is >= d_v-2. Hence D <= t+2.
# Charge a nonzero cycle-edge term to the run of its higher-degree end.
# There are <= ell+2 such cycle edges and <= ell+1 chord-bearing vertices.
ratios = []
for t in range(1, 13):
    A, B = weights(t+2)
    u = ((3*t+2)*A+(3*t+1)*B)/t
    assert u < 1
    ratios.append(u)
for j in range(1, 7):
    print("n=48,96 j", j, "S/(2j) at most",
          permille(max(ratios[:2*j])), "/1000")
```


