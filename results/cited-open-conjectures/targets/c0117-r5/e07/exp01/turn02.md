```python
from pathlib import Path
from runpy import run_path
from collections import Counter

module = Path("/tmp/lis-gessel-ocuqbii7/experiment.py")
exp = run_path(str(module))
A = exp["rows"](513)
exp["scan"](A, 257, 512)

# Check the degree-4 trend by direct convolutions and exact cross-products.
coeff = exp["coeff"]
by_n, by_gap = Counter(), Counter()
previous_n = {}
best = None
for n in range(193, 513):
    previous_gap = None
    for gap in range(9):
        m = n-gap
        r = coeff(A, m, n, 4)
        delta = coeff(A, m-1, n+1, 4)-r
        if gap in previous_n:
            a, b = previous_n[gap]
            cmp = delta*b-a*r
            by_n[(cmp > 0)-(cmp < 0)] += 1
        if previous_gap is not None:
            a, b = previous_gap
            cmp = delta*b-a*r
            by_gap[(cmp > 0)-(cmp < 0)] += 1
        previous_n[gap] = previous_gap = delta, r
        if best is None or delta*best[1] < best[0]*r:
            best = delta, r, (m,n,4)
print("Degree-4 D/R comparison signs at successive n with gap fixed:", dict(by_n))
print("Degree-4 D/R comparison signs at successive gaps with n fixed:", dict(by_gap))
print("Degree-4 minimum:", best[2], "approx", best[0]/best[1])
print("Full requested coefficient count:",
      sum(2*n-g-max(49,(n-g+1)//2)-3 for n in range(193,513) for g in range(9)))
```
