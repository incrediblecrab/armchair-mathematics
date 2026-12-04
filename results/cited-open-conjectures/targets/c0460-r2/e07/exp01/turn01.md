```python
from fractions import Fraction as F
from math import isqrt

k = 257
K = 2*k - 2
Dmax = K + 3
T = 10**9

def sqrt_upper(a, b=1):
    return F(isqrt((T*T*a)//b) + 1, T)

# Upper bound on the two positive terms when deleting the edge from
# the degree-two cycle vertex to its lower-degree neighbor.
f2 = sqrt_upper(2) - 1
def deletion_bound(p):
    if p == 2:
        return 2*f2
    return f2 + (sqrt_upper(p, p-1)-1)*(p-2+sqrt_upper(2))

worst, p = max((deletion_bound(p), p) for p in range(2, Dmax+1))
assert worst < 1
print("degree-two deletion: p range, maximizer, certified upper bound:",
      (2, Dmax), p, worst)

# Thus suppressing unmarked degree-two core vertices only contracts
# bridge corridors. The resulting endpoint graph is SIMPLE: a parallel
# pair or loop created by suppression would put a suppressed vertex on
# a cycle. Its h vertices therefore satisfy h >= max(c)+1 >= Delta.
#
# A core spanning tree can contain the whole core star of a vertex of
# degree c. Extend it by all tails. A diameter path misses at least c-2
# core neighbors and t-2 tail leaves, disjoint sets. Since
# H >= 2 + (#vertices outside this path), H >= t+Delta-3.
#
# Put s=1/sqrt(2), x=1/sqrt(c+b). After subtracting t, the endpoint
# contribution to the defect bound is exactly
# A = c*(s-x)^2 + b*((1-x)^2-1)
#   = 1+c/2 - (sqrt(2)*c+2*b)/sqrt(c+b).
# Each direct edge additionally subtracts 2*(s-x_u)*(s-x_v).
def charge_at_most(c, b, bound):
    v = 1 + F(c, 2) - bound
    if v <= 0:
        return True
    # Compare sqrt(c+b)*v <= sqrt(2)*c+2*b, without rounding.
    q = (c+b)*v*v - 2*c*c - 4*b*b
    return q <= 0 or q*q <= 32*c*c*b*b

alpha = F(1, 18)
# Every nonbridge is direct, with both endpoint degrees >=3. Its
# subtraction exceeds 1/30: (5/3-1/30)^2 > 8/3.
assert (F(5, 3) - F(1, 30))**2 > F(8, 3)
# Removing bridges leaves cyclic components C of total rank k.
# The number of cyclic edges is k + sum_C(|V(C)|-1) >= k+2.
cyclic_credit = F(k+2, 30)

for lo, hi, slope in [(161, 191, F(5, 12)), (192, Dmax, F(1, 2))]:
    types = [(c,b) for b in (0,1) for c in range(2, hi-b+1)
             if (c,b) != (2,0)]
    assert all(charge_at_most(c, b, alpha+slope*(c-3))
               for c,b in types)
    # sum(c-3)=K-h. No histogram enumeration or length cutoff needed.
    bounds = [(slope*K + (alpha-slope)*D - (D-3), D)
              for D in range(lo, hi+1)]
    raw, at = max(bounds)
    assert raw - cyclic_credit < 0
    print("Delta range", (lo, hi), "endpoint types", len(types),
          "worst Delta", at, "S-H upper before cyclic credit", raw,
          "after cyclic credit", raw-cyclic_credit)

print("Rank-257 profiles with Delta >= 161 still eligible for a violation: 0")
```
