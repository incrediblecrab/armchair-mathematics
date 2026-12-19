```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

# Remove the dependence on cycle order from the packing certificate.
# Use j for the ACTUAL loss k-rad. Every short arc has weight w=span-1 <= 2j.
def signatures(total, low, high):
    if total == 0:
        yield ()
    for w in range(low, min(total, high) + 1):
        for rest in signatures(total - w, w, high):
            yield (w,) + rest

def packing_cutoff(j):
    # If some edge-disjoint packing saves >2j, take a deletion-minimal one.
    # Its weight T is at most 4j, and deleting ANY w leaves T-w <= 2j.
    best, witness = -1, None
    for T in range(2*j + 1, 4*j + 1):
        for ws in signatures(T, T - 2*j, 2*j):
            # Replacing these arcs by chords leaves an L=n-T vertex core
            # cycle. Since L<2r, every core vertex needs a distant ear.
            # From the nearer endpoint of a weight-w ear, every interior
            # vertex is within floor((w+2)/2), using its chord. On the core,
            # at most max(0,L-2h) vertices are distance >=h from BOTH ends.
            # Substitute h=r-floor((w+2)/2) and L-2r=2j-T.
            cover = sum(max(0, 2*j - T + 2*((w + 2)//2)) for w in ws)
            if T + cover > best:
                best, witness = T + cover, ws
    return best, witness

Q = 10**12
@lru_cache(None)
def edge_upper(a, b):
    if a == b:
        return F(0)
    assert a < b
    u, l = isqrt(Q*Q//a) + 1, isqrt(Q*Q//b)
    return F((u-l)**2, Q*Q)

@lru_cache(None)
def budgets(D):
    A = edge_upper(2, D)
    B = max(edge_upper(a,b) * F((a-2)*(b-2), a+b-4)
            for a in range(3, D+1) for b in range(a, D+1))
    return A, B

def run_ratio(t):
    A, B = budgets(t+2)
    return ((3*t+2)*A + (3*t+1)*B)/t

def ceil1000(x):
    return -((-1000*x.numerator)//x.denominator)

for j in range(1, 7):
    N, ws = packing_cutoff(j)
    # If n>N, maximum packing T <= 2j. Full circular arc coverage
    # then implies n<=3T+1 by the longest-arc argument from turn 3.
    # So above the following cutoff *all* covered runs are linear.
    cutoff = max(N, 6*j+1)//2*2
    A, B = budgets(2*j+2)
    small = cutoff*(A+B)/(2*j)
    large = max(run_ratio(t) for t in range(1, 2*j+1))
    assert max(small, large) < F(9,10)
    print("loss", j, "oversaving_packing_requires_n_at_most", N,
          "extremal_signature", ws, "small_even_order_cutoff", cutoff,
          "ceil_1000_times_S_over_2j_bounds", (ceil1000(small), ceil1000(large)))
print("All even orders, actual losses 1..6: S < (9/10)*2j, hence R-rad > j/10.")
```
