```python
from fractions import Fraction
from math import comb

for a, b, W, A in [(1, 2, 5, 0), (3, 4, 15, 12)]:
    n = 2*A + W
    support = tuple(A+s for s in (0, a, b, W-b, W-a, W))
    M = tuple(sum((-1)**k * comb(n, k) * (2*k-n)**j for k in support)
              for j in range(5))
    row = [int(k in support) for k in range(n+1)]
    degree = -1
    for j in range(n+1):
        if row[0]:
            degree = j
        row = [v-u for u, v in zip(row, row[1:])]
    actual = Fraction(comb(A+W, a), comb(A+a, a))
    required = Fraction(W*b*(W-b), (b-a)*(W-2*a)*(W-a-b))
    print("n, support, actual/required a-ratios, M0..M4, interpolation degree:",
          n, support, (str(actual), str(required)), M, degree)
```
