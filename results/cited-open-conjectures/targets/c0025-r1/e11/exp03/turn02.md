```python
from fractions import Fraction as F

# In a j-cycle with ANY prescribed norm, the probability of landing
# in F_(q^d) is at most (q-1) q^(d-j) <= 2^(d-j) when j-d >= 2.
def h(j, k):
    ds = [d for d in range(1, k + 1) if j % d == 0]
    return sum((F(1, 2**(j-d)) for d in ds
                if not any(e > d and e % d == 0 for e in ds)), F(0))

# b[m] is a lower bound for the mass of permutations of m letters
# with all cycles longer than k and all their field degrees > k.
# Conditioning first on the tuple of individual norms leaves the
# torus scalars independent, so products of (1-h) are valid for SL.
for k in (3, 4, 5):
    c = F(2, 5*k)
    b = [F(1)]
    for m in range(1, 19):
        b.append(sum(((1-h(j,k))*b[m-j] for j in range(k+1, m+1)), F(0))/m)
    m0 = min(range(k+1, 19), key=b.__getitem__)
    # For j >= 13, h(j,k) <= (2^(k+1)-2)*2^(-j).
    C = 2**(k+1)-2
    S = sum((h(j,k) for j in range(k+1, 13)), F(0)) + F(C, 2**12)
    assert S <= F(3,4) and F(C, 2**13) <= F(1,100)
    assert b[m0] >= c and b[k+1]-c >= F(1,20)
    # For m >= 19, retain the surplus b[k+1]-c in the recurrence.
    # Both j=m and j=m-k-1 have 1-h(j,k) >= 99/100.
    slack = F(99,100)*(1+b[k+1]-c) - c*(2*k+1+S)
    assert slack > 0
    print("k, base minimizer m, b[m], b[k+1]-c, sum(h) upper bound, induction slack:",
          k, m0, b[m0], b[k+1]-c, S, slack)

# For k >= 6, h(j,k) <= 2^(1-ceil(j/2)) by summing over ALL
# d <= floor(j/2). The bound is <= 1/8 for j>=7, sums to 1/2
# over j>=7, and is <= 1/64 for j>=2k+2.
# For k+1 <= m <= 2k+1, b[m]=(1-h(m,k))/m.
# For m>=2k+2, m*b[m] >= 63/64+c*(m-2k-1-1/2).
large_base = F(7,8)*F(6,13)  # lower bound for k*b[m] in the base
large_step = F(63,64) - F(2,5)*(2+F(3,2*6))
assert large_base >= F(2,5) and large_step > 0
print("k>=6: base k*b[m] lower bound, induction slack:", large_base, large_step)

# Allow arbitrary cycles on the remaining i<k letters. There is only
# one such decomposition for each admitted configuration: these are
# precisely the letters in cycles of length <= k. Their total
# dimension is < k, and no other cycle supplies a factor of degree <= k.
# Thus delta >= sum(b[n-i] for i=0,...,k-1) >= k*c for all n>=2k.
print("all-field, all-rank lower bound and gap:", F(2,5), F(2,5)-F(89,325))
```
