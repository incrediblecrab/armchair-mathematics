```python
from fractions import Fraction as F
from collections import defaultdict

# Signed normalization b_n = product_{i<n} w(i).
# Each pair (c,e) represents c*z**e, z=lambda_m, for the level-m tail.
# Reflection moment of x=e_{d-1} at n=j*d+1 is I_m(j+1)/(lambda_0*b_j^m),
# where I_m(l) is the Haar mean of the length-l tail product.
def weight(j):
    u, e = j+1, 1
    while u % 3 == 0:
        u, e = u//3, 3*e
    return (1 if u%3 == 1 else -1), e

def mean_ratio(n):  # I_m(n)/b_n^m
    if n == 0: return F(1), 0
    if n % 2: return F(0), 0
    j, r = divmod(n, 3)
    if r in (0, 2):
        c, e = mean_ratio(j)
        return c/(3 if r == 2 else 1), 3*e
    c, e = mean_ratio(j+1)
    s, f = weight(j)
    return c*s/3, 3*(e+f)-1

def old(j):  # in units Delta=lambda_m/(3*lambda_0)
    s, f = weight(j)
    c, e = mean_ratio(j+1)
    return 3*s*c, f+e-1

print("Nonzero signed moments n=j*d+1 below 7D, in units Delta (coefficient, z exponent):")
print([(j,old(j)) for j in range(63) if old(j)[0]])
for stop in (9,54,63):
    l1, l2sq = defaultdict(F), defaultdict(F)
    for j in range(2,stop):   # excluding the first defect j=1, to be repaired
        c, e = old(j)
        if c:
            l1[e] += abs(c)
            l2sq[2*e] += c*c
    print("n <", stop, "*d: residual old l1, l2 squared by exponent",
          sorted(l1.items()), sorted(l2sq.items()))
```

