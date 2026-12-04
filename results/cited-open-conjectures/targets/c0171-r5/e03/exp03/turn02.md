```python
from collections import Counter
from functools import lru_cache
from math import isqrt

# Screen all segment lengths at once. h = base order, b = base cycle rank.
# The base is connected and leafless; suppressing degree-2 vertices gives
# sum_{d>=3}(d-2) = 2b-2. A rung joins the two copies of its base vertex.
Q = 10**12

@lru_cache(None)
def unit(p):
    z = isqrt(Q*Q//p)
    return z, z + (z*z*p != Q*Q)

@lru_cache(None)
def aup(d, rung):
    D = d+rung
    # Upper bound, scaled by Q, for d*(1/sqrt(2)-1/sqrt(D))^2.
    return (Q*d*(D+2)+2*D-1)//(2*D) - 2*d*unit(2*D)[0]

@lru_cache(None)
def leaflo(M):
    # All old neighbors of a new, distinct support still have degree >=2.
    # Its attachment cost is >= (1-1/sqrt(8))/sqrt(M+1).
    return unit(M+1)[0]-unit(8*(M+1))[1]

def partitions(s, least=1):
    if not s:
        yield ()
    for i in range(least,s+1):
        for tail in partitions(s-i,i):
            yield (i,)+tail

def decorations(items):
    if not items:
        yield (),0,0,0
        return
    d,m = items[0]
    for tail,A,j,H in decorations(items[1:]):
        for k in range(m+1):
            yield (((d,m,k),)+tail,
                   A+(m-k)*aup(d,0)+k*aup(d,1),
                   j+k, max(H,d if k else 0))

def margins(delta,M,H,j,A):
    # Normalize any base spanning tree T to have zero signs. Its two copies
    # can be joined by a single edge when the lift is connected. A T extending
    # a delta-star gives >=2*delta-2 leaves. At a rung of base degree H, use
    # the H-star instead and join at its interior: >=2*H leaves.
    # Another tree uses one intact T and a forest on the other sheet with one
    # component per rung, rooted at that rung: >=j leaves on that sheet.
    # A spanning tree with L leaves gives 2r <= 2h-L+2, and r is integral.
    B = max(delta-2,H-1,(j-1)//2)  # h-r >= B
    # R >= h-A/Q: rung edges have zero degree discrepancy; on a base edge,
    # (x-y)^2 <= x^2+y^2 for x=1/sqrt(2)-1/sqrt(D_u), y analogously.
    # For one leaf to raise r, its support must be at distance r from BOTH
    # sheet copies of an old center. The nearer distance equals the base
    # distance, <= diam(base) <= h-delta+1 by the delta-star tree.
    # Thus the final singleton radius is also <= h-delta+2.
    lam = leaflo(M)
    return (B*Q-A,
            max(delta-2,B-1)*Q+lam-A,
            (B-1)*Q+2*lam-A)

print("Scaled certified lower margins for (bare, one private leaf, >=2 distinct supports); Q =",Q)
print("Columns: no rungs | one or two rungs | arbitrary rungs (including none)")
for b in range(2,12):
    best = [[None]*3 for _ in range(3)]
    fail = Counter()
    cells = 0
    for part in partitions(2*b-2):
        ds = Counter(x+2 for x in part)
        delta = max(ds)
        for dec,A0,j0,H0 in decorations(sorted(ds.items())):
            # q = number of runged degree-2 vertices; unmarked degree-2
            # vertices contribute nothing to A. Once q >= 2*delta+2 the
            # rung-count term controls B and B-1 >= delta-2. For q -> q+2
            # all three margins increase by Q-2*aup(2,1)>0. Check both parities.
            for q in range(2*delta+4):
                j = j0+q
                H = max(H0,2 if q else 0)
                M = max(delta,H+1)
                vals = margins(delta,M,H,j,A0+q*aup(2,1))
                cells += 1
                groups = (0,2) if j==0 else (1,2) if j<=2 else (2,)
                for g in groups:
                    if min(vals)<0:
                        fail[g] += 1
                    for i,x in enumerate(vals):
                        if best[g][i] is None or x<best[g][i][0]:
                            best[g][i] = (x,dec,q)
    print("b",b,"cells",cells,"unresolved cells",[fail[g] for g in range(3)],
          "margins",[[v[0] for v in group] for group in best])
    if fail[2]:
        print("  weakest arbitrary-rung cell per leaf category: (margin, (degree,count,runged)*, runged degree-2 count)",best[2])
assert 2*aup(2,1)<Q
```
