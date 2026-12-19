```python
from fractions import Fraction as Q
from math import gcd
from sympy import divisors, mobius

def full_degree(q, k):
    # Count norm-one scalars of degree exactly 2k by subfield inversion.
    N = q**k + 1
    return sum(int(mobius(2*k//e)) * gcd(N, q**e - 1)
               for e in divisors(2*k))

def block_mass(m, q):
    # A nondegenerate minus 2k-space with irreducible restriction, 2k > m,
    # excludes every invariant m-space. Such a block is unique if it exists.
    # The norm-one torus has normalizer of order 2k(q^k+1) in O^-(2k,q).
    return sum(Q(full_degree(q, k), 2*k*(q**k+1))
               for k in range(m//2+1, m))

target = Q(89, 325)
for m, q in [(5, 2), (5, 4), (5, 8), (7, 2), (9, 2), (11, 2)]:
    B = block_mass(m, q)
    print((m, q), "certified derangement subset mass", B, "gap", B-target)

# For k=4,5,6 the non-full-degree sets have sizes 1, q+1, q^2+1.
# Their fractions are largest at q=2 (divide q^k+1 by these sizes).
small = [Q(full_degree(2, k), 2**k+1) for k in (4, 5, 6)]
print("full-degree fractions at q=2, k=4,5,6:", small)

# For k>=7, all proper subfields of F_(q^(2k)) are covered by
# maximal subfields. The index-2 subfield contributes just 1.
# For odd prime index p|k the intersection has order q^(k/p)+1.
# Removing the shared identity, the bad count is bounded by
# 1+sum(q^j, 1<=j<=floor(k/3)) < 2*q^floor(k/3).
large = 1 - Q(2, 2**(7-7//3))
full_floor = min(*small, large)
print("uniform full-degree fraction lower bound for k>=4:", full_floor)

# For m=2t+1 the sum of 1/(2k), t+1<=k<=2t, increases with t:
# its increment is (1/(2t+1) - 1/(2t+2))/2.
odd_rank_floor = full_floor * sum(Q(1, 2*k) for k in (4, 5, 6))
# For m=5 the two full-degree fractions increase with q:
# 1-1/(q^2-q+1) and 1-1/(q^4+1), respectively.
rank5_floor = block_mass(5, 4)
for scope, bound in [("odd m>=7, even q", odd_rank_floor),
                     ("m=5, even q>=4", rank5_floor)]:
    assert bound > target
    print(scope, "delta >=", bound, "gap >=", bound-target)
```
