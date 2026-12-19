```python
from itertools import product
from math import isqrt
from collections import Counter
import sympy as sp

# Let F = sum_edges (1/sqrt(d_u)-1/sqrt(d_v))^2 = n-2R.
# A spanning tree with ell leaves gives n-2rad >= ell-2:
# a diametral path in the tree omits at least ell-2 leaves.
#
# Ring: write A=sum(a), B=sum(b), E=A+2B, d_i=2+a_i+b_i+b_{i-1}.
# A bypass always has an internal vertex, so cutting it at an endpoint
# gives a pendant tail. The four backbone paths can be cut to form a tree.
# The resulting tree has at least A+B leaves. If a hub has no arms, break
# a backbone link at that hub and direct all its bypass tails away from it:
# the hub itself supplies an additional leaf. A nonbare ring also admits
# a spanning tree extending a 3-star, hence at least three leaves.
#
# Set delta(d)=(1/sqrt(2)-1/sqrt(d))^2. Every hub-to-hub segment costs
# at most delta(d)+delta(e) in F, including a direct edge (d,e >= 2).
# The largest arm cost at a given hub is the direct leaf edge, costing
# delta(d) + 1/2 - (2-sqrt(2))/sqrt(d). Consequently
# F <= A+B-S-C, S=sum_i(sqrt(2*d_i)-2), C=(2-sqrt(2))*sum_i a_i/sqrt(d_i).
#
# If E>=6, then S>=2: putting y_i=sqrt(2*d_i)-2 >=0 gives
# 2E=4S+sum y_i^2 <=4S+S^2. Thus ell-2 >= A+B-2 >= F.
# Exactly enumerate all remaining nonbare degree configurations, certifying
# 2(R-rad) >= ell-2-A-B+S+C by integer square-root enclosures.
def compositions(k):
    for x in range(k+1):
        for y in range(k-x+1):
            for z in range(k-x-y+1):
                yield (x, y, z, k-x-y-z)

Q = 10**8
sqrt2_upper = isqrt(2*Q*Q)+1
for E in range(1, 6):
    rows = []
    for B in range(E//2+1):
        A = E-2*B
        for b, a in product(compositions(B), compositions(A)):
            d = tuple(2+a[i]+b[i]+b[i-1] for i in range(4))
            ell = max(3, A+B+int(0 in a))
            Slo = sum(isqrt(2*v*Q*Q)-2*Q for v in d)
            Clo = (2*Q-sqrt2_upper)*sum(k*isqrt(Q*Q//v) for k,v in zip(a,d))
            twice_margin_lo = (ell-2-A-B)*Q*Q + Slo*Q + Clo
            assert twice_margin_lo > 0
            rows.append((twice_margin_lo, a, b, d, ell))
    lo, a, b, d, ell = min(rows)
    print("E, configurations, certified floor lower bound on 1000*(R-rad):",
          E, len(rows), 1000*lo//(2*Q*Q),
          "tightest bound at a,b:", a, b)
print("Ring reduction: all E>=6 certified by S>=2; E=0 is a cycle.")

# Clique: use a subdivided spanning star rooted at a hub incident with
# at most floor(2j/q) of the j subdivided edges (by averaging).
# Each off-star subdivided edge supplies a pendant tail. Attach these
# tails away from one protected nonroot hub. The star's q-1 leaves never
# decrease in number, and the protected hub adds one to the tail count.
# Thus ell >= max(q-1, j-floor(2j/q)+1). Exactly F=j*(1-x)^2,
# x=sqrt(2/(q-1)). Check the all-q algebra used in both ranges j<=q, j>=q.
q, x, j = sp.symbols("q x j", positive=True)
p = (1-x)**2
print("Clique: (q*x)^2-9, after substituting x^2=2/(q-1):",
      sp.factor(2*q*q/(q-1)-9))
print("Clique: q*(1-p)-q*x =", sp.factor(q*(1-p)-q*x))
print("For j<=q, (q-3-j*p) - (q*(1-p)-3) =", sp.factor((q-3-j*p)-(q*(1-p)-3)))
print("For j>=q, (j*(1-2/q)-1-j*p) - (q*(1-p)-3) =",
      sp.factor((j*(1-2/q)-1-j*p)-(q*(1-p)-3)))
print("For q>=4, q*x>3 and 0<x<1, so q*(1-p)>3 and 1-2/q-p>0.")
```
