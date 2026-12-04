```python
from fractions import Fraction as F
from math import gcd, lcm

# Remove 10^6 I for the target bound and another 3 I for rounding
# errors from the three off-diagonal entries in each row.
lo = [23104993115, 7434519857, 5766957256, 5304253442,
      5141862640, 5080619044, 5058128463]
B = [[F(lo[i+j] - (1000003 if i == j else 0)) for j in range(4)]
     for i in range(4)]
R = [row[:] for row in B]
terms = []
for k in range(4):
    row = R[k]
    assert row[k] > 0
    d = lcm(*(x.denominator for x in row))
    v = [int(x*d) for x in row]
    g = gcd(*v)
    v = [x//g for x in v]
    weight = F(g,d)**2 / row[k]
    terms.append((weight,v))
    print("square weight =", weight, "linear form coefficients =", v)
    R = [[x-weight*v[i]*v[j] for j,x in enumerate(r)] for i,r in enumerate(R)]
assert all(x == 0 for row in R for x in row)
assert all(sum(w*v[i]*v[j] for w,v in terms) == B[i][j]
           for i in range(4) for j in range(4))
```

