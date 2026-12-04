```python
from math import comb
from fractions import Fraction
from collections import Counter

n = 8279
lo, hi = 2657, 2818
assert (n-hi, n-lo) == (5461, 5622)
C = {k: comb(n, k) for k in range(lo, hi+1)}

# For the largest occupied reflection pair t, use the cubic test
# P_t(k) = (n-2k)((n-2k)^2 - (n-2t+4)^2).
# Its exact pairing is a linear combination of M_0,...,M_3.
closed = Counter()
worst = Fraction(0)
worst_at = []
for t in range(lo, hi+1):
    a = (n-2*t+4)**2
    coeff = (n**3-a*n, 2*a-6*n*n, 12*n, -8)
    def P(k):
        return sum(v*k**j for j,v in enumerate(coeff))

    weights = {}
    for k in range(lo, t+1):
        assert P(k) == (n-2*k)*((n-2*k)**2-a)
        assert P(n-k) == -P(k)
        weights[k] = (-1)**k * C[k] * P(k)
        assert weights[k] == (-1)**(n-k) * C[k] * P(n-k)

    lead = weights[t]
    assert lead != 0
    # Each smaller pair independently has multiplicity 0, 1 or 2.
    # This is the exact maximum cancellation in the direction opposite lead.
    opposing = 2*sum(abs(w) for k,w in weights.items() if k<t and w*lead<0)
    for left,right in ((1,0),(0,1),(1,1)):
        magnitude = (left+right)*abs(lead)
        assert opposing < magnitude, (t,left,right)
        closed[left,right] += 1
        ratio = Fraction(opposing, magnitude)
        if ratio > worst:
            worst, worst_at = ratio, [(t,left,right)]
        elif ratio == worst:
            worst_at.append((t,left,right))

assert sum(closed.values()) == 3*(hi-lo+1) == 486
print("closed by leading pair assignment:", dict(closed))
print("total nonempty-support branches closed:", sum(closed.values()))
print("maximum opposing/leading ratio attained at:", worst_at)
print("exact bracket: floor(10^9 * maximum ratio) =", (10**9*worst.numerator)//worst.denominator)
print("maximum ratio < 4/5:", 5*worst.numerator < 4*worst.denominator)
print("normalized full profiles remaining: F identically zero")
```
