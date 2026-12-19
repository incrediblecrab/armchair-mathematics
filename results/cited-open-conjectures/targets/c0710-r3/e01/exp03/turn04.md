```python
from functools import lru_cache
from math import prod
from sympy import primerange

# Sharpen the Gram test for the remaining ranks. Use d=2,3,5,...,p_m:
# for two odd roots x<y the agreeing d's divide (y-x)/2 and the
# disagreeing d's divide (y+x)/2. At d=2 the label is the sign mod 4.
# Write P=q/4, H=x_max-x_min, T=x_max+x_min, r=H/T; HT=4Ps.
# For the Gram entry with weights log2(d), this gives the exact bounds
# L=log2(r/[s(1+r)^2]) <= G_ij <= U=log2(sr).
#
# Use integer weights w=floor(B log2(d)); rounding any signed sum costs
# <m units. For integer bounds l<=G_ij<=u with l+u<=0,
# sum_off G_ij^2 <= (l+u)*sum_off G_ij - m(m-1)*l*u.
# Bound the LHS from the COLUMN Gram and the linear term from column sums.
B = 2048
primes = list(map(int, primerange(2, 500)))

@lru_cache(None)
def lb(n):
    return (n**B).bit_length()-1

def test(m):
    h = m//2
    s = h*(3*h+(1 if m%2 else -1))//2 - 1
    w = [lb(d) for d in primes[:m]]
    A, W = sum(w), sum(t*t for t in w)
    M = m*(m-1)
    # Column dot products are odd for odd m. For m=2 mod 4,
    # columns with the same parity of minus-count have |dot| >= 2.
    extra = A*A-W if m%2 else max(0, 2*A*A-4*W) if m%4==2 else 0
    lhs = m*m*W-m*A*A+extra
    sum_lower = -(m-(m%2))*A
    best_gap = None
    worst_cell = None
    for e in range(41):
        den = 64 << e
        for k in range(32,64):
            # k/den <= r <= (k+1)/den. Since r/(1+r)^2 increases on
            # [0,1], use L at the left endpoint and U at the right.
            l = lb(k)+lb(den)-lb(s)-2*lb(den+k)-3-m
            u = lb(s)+lb(k+1)-lb(den)+2+m
            if M*u < sum_lower:
                continue
            assert l+u <= 0
            gap = lhs-((l+u)*sum_lower-M*l*u)
            if best_gap is None or gap < best_gap:
                best_gap, worst_cell = gap, (k, k+1, den)
    # For r <= 2^-41, the upper bound alone contradicts the mean.
    assert M*(lb(s)+1-41*B+m) < sum_lower
    return best_gap, worst_cell

excluded, remaining = [], []
for m in range(49,79):
    gap, cell = test(m)
    (excluded if gap is None or gap > 0 else remaining).append(m)
    print("m", m, "minimum integer margin", gap, "at r cell", cell)
print("Additional exact exclusions:", excluded)
print("Still to decide:", remaining)
```
