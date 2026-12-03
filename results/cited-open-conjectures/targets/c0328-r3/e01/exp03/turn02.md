```python
from itertools import combinations
from math import comb

# For b=6, certify the same window on each ray c=c0+60*n, n>=0.
K = 2*(89 + 5*60) + 24

def restricted(r):
    h = [1] + [0]*K
    for i in range(2, r+1):
        for k in range(i, K+1):
            h[k] += h[k-i]
    return h

H3, H6 = restricted(3), restricted(6)
pair_shifts = [i+j for i, j in combinations(range(1, 7), 2)]

def H(table, k):
    return table[k] if k >= 0 else 0

def gap(c, t):
    k = 2*c+t
    return (H6[k] - sum(H(H6, c+t-i) for i in range(1, 7))
            + sum(H(H6, t-shift) for shift in pair_shifts)
            - H3[k] + sum(H(H3, t-i) for i in range(1, 4)))

def product_slopes(table, r, s, hi):
    p = table[:hi+1]
    for shift in range(s+1, s+r+1):
        for k in range(hi, shift-1, -1):
            p[k] -= p[k-shift]
    return p

values = {}
for c in range(30, 390):
    hi = 2*c+24
    left = product_slopes(H6, 6, c, hi)
    right = product_slopes(H3, 3, 2*c, hi)
    for t in range(-24, 25):
        v = gap(c, t)
        assert v == left[2*c+t] - right[2*c+t]
        values[c, t] = v

# On each ray the gap is a polynomial of degree <=4: H6 has period
# dividing 60 and degree <=4, H3 period dividing 6 and degree <=1.
minima = [None]*5
nonpositive = [0]*5
leading = set()
for c0 in range(30, 90):
    for t in range(-24, 25):
        row = [values[c0+60*n, t] for n in range(5)]
        coeff = []
        while row:
            coeff.append(row[0])
            row = [b-a for a, b in zip(row, row[1:])]
        assert sum(a*comb(5, j) for j, a in enumerate(coeff)) == values[c0+300, t]
        for j, a in enumerate(coeff):
            rec = (a, c0, t)
            if minima[j] is None or rec < minima[j]:
                minima[j] = rec
            nonpositive[j] += (a <= 0)
        leading.add(coeff[4])

print("Rays:", 60*49, "direct product checks:", len(values))
print("Minimum (Newton coefficient, c0, t) by order 0..4:", minima)
print("Nonpositive Newton coefficient counts by order:", nonpositive)
print("Fourth differences:", sorted(leading))
_, c0, t = minima[0]
k = 2*c0+t
print("Smallest base gap: (3,b,c,d;k), slopes:",
      (3,6,c0,2*c0,k), product_slopes(H6,6,c0,k)[k],
      product_slopes(H3,3,2*c0,k)[k])
```
