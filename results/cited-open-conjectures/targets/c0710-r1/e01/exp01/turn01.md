```python
from math import gcd, isqrt
import sympy as sp

units = [r for r in range(24) if gcd(r, 24) == 1]
print("Unit square residues mod 24:", sorted({r*r % 24 for r in units}))
roots = [r for r in range(24) if r*r % 24 == 1]
classes = sorted({r % 6 for r in roots})
assert roots == [r for r in range(24) if r % 6 in classes]
print("Admissible root classes mod 6:", classes)

j, k = sp.symbols("j k", integer=True, nonnegative=True)
# At fixed first root, consecutive admissible roots minimize the last square.
for parity in (0, 1):
    m = 2*j + parity
    b = j*(3*j + (1 if parity else -1))/2
    for i, first in enumerate(classes):
        # The m-th root is m-1 positions after the first in the two-class cycle.
        cycles, last_class = divmod(i + parity - 1, 2)
        last = 6*(j + cycles) + classes[last_class]
        span = ((last + 6*k)**2 - (first + 6*k)**2)/24
        gap = sp.expand(span - b)
        print(f"m={m}, first={first}+6k: span minus b_m at k=0 =",
              gap.subs(k, 0), "; increase per shift =", gap.coeff(k))

m = 13
first_roots = [r for r in range(1, 6*m + 1) if r*r % 24 == 1]
b13 = (first_roots[m-1]**2 - 1)//24
print("b_13 =", b13)
for first in classes:
    a = first**2
    last = [r for r in first_roots if r >= first][m-1]
    end_index, rem = divmod(last**2 - a, 24)
    assert rem == 0
    print(f"a={a}, q=24: 13th square={last}^2 at index {end_index}")
    for N in (b13, b13 + 1):
        hits = [n for n in range(N) if isqrt(a + 24*n)**2 == a + 24*n]
        print(f"  N={N}: count={len(hits)}, zero-based square indices={hits}")
```
