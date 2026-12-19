```python
from fractions import Fraction as F
from itertools import product
from math import isqrt

# u has order 13; a and b rotate its two fixed triangles. Work on
# A=<a,b> of order 9. Each graph eigenspace is defined over Q and
# extends to Fi24:2. An outer vertex of either triangle centralizes u
# and inverts that triangle's rotation without changing the other.
# Thus all four u*a^(+-1)*b^(+-1) have the same two traces.
# Replacing u by another generator also preserves the traces, by
# rationality and the Chinese remainder theorem (keep exponent 1 mod 3).
# Consequently the two distinct deranging order-39 columns agree on
# both rows, even if they are not conjugate inside Fi24'.
at_u, at_ua = (4, 1), (1, 1)
c = 117
bound = isqrt(c - 1)
pairs = [(x, -1-x) for x in range(-bound, bound+1)
         if 1 + x*x + (-1-x)**2 <= c]
print("one-column bound:", pairs)

# Averaging over A gives tr(u | V^A), a rational algebraic integer.
def invariant_traces(pair):
    return tuple(F(h + 4*k + 4*t, 9)
                 for h, k, t in zip(at_u, at_ua, pair))

pairs = [p for p in pairs if all(t.denominator == 1
                                 for t in invariant_traces(p))]
print("after averaging over A:", [(p, invariant_traces(p)) for p in pairs])

# The two distinct full character-table columns are orthogonal with
# squared norm 117 each. Their sum has squared norm 234; its entries
# on the trivial row and the two eigenspace rows are 2, 2*x and 2*y.
pairs = [p for p in pairs if 4*(1 + sum(t*t for t in p)) <= 2*c]
assert pairs == [(-2, 1)]
print("unique deranging order-39 trace pair:", pairs[0])

# Recover the trace of u on every A-weight space by Fourier inversion.
# Summing inverse exponents reduces the two nontrivial cube roots to -1.
for j, degree in enumerate((57477, 249458)):
    weights = {}
    for i, k in product(range(3), repeat=2):
        li, lk = (2 if i == 0 else -1), (2 if k == 0 else -1)
        w = F(at_u[j] + (li+lk)*at_ua[j] + li*lk*pairs[0][j], 9)
        assert w.denominator == 1
        weights[i, k] = int(w)
    assert sum(weights.values()) == at_u[j]
    print(degree, "tr(u) on A-weights (trivial, one nonzero, both nonzero):",
          [weights[k] for k in ((0,0), (1,0), (1,1))])

# On 33 and 29 the second degree has defect zero for 11 and 29,
# respectively. The zero permutation-character value forces the first
# trace to be -1. This now gives both ordinary row values on all six
# supplied deranging columns, not just their sums.
known = [(29, 29, 2, (-1, 0)), (33, 33, 2, (-1, 0)),
         (39, 117, 2, pairs[0])]
assert all(1 + sum(p) == 0 for _, _, _, p in known)
subtotal = sum(F(m, c) for _, c, m, _ in known)
print("order, centralizer, class count, ordinary traces:", known)
print("certified subtotal:", subtotal, "remaining threshold:", F(89,325)-subtotal)
```
