```python
from math import gcd, isqrt
import sympy as sp

units = [r for r in range(24) if gcd(r, 24) == 1]
print("Primitive square residues mod 24:", sorted({r*r % 24 for r in units}))
roots = [r for r in range(1, 25) if r*r % 24 == 1]
print("Root classes mod 24:", roots)
base = [r for r in roots if r <= 6]
assert roots == [6*t + b for t in range(4) for b in base] and base == [1, 5]

j = sp.symbols("j", integer=True, positive=True)
t = sp.symbols("t", integer=True, nonnegative=True)

# The root at zero-based index 2*j+h in the ordered list of positive roots.
def root(j, h):
    return 6*(j + h//2) + base[h % 2]

for e in (0, 1):
    # k = 2*j + e; T is the index of the kth square in 1,25,49,...
    T = sp.expand((root(j, e-1)**2 - 1)/24)
    print(f"k = 2*j+{e}: T_k = {T}")
    for i, b in enumerate(base):
        first = 6*t + b
        last = 6*t + root(j, i+e-1)
        span = (last**2 - first**2)/24
        excess = sp.expand(span - T)
        print(f"  start root 6*t+{b}: span - T_k =",
              excess.subs(t, 0), "+ t *", sp.diff(excess, t))
        assert sp.diff(excess, t, 2) == 0

hits = [n for n in range(58) if isqrt(1 + 24*n)**2 == 1 + 24*n]
print("Benchmark square indices through index 57:", hits)
print("Q(57;24,1), Q(58;24,1):", sum(n < 57 for n in hits), len(hits))
for i, b in enumerate(base):
    last = root(6, i + 1 - 1)  # k = 13 = 2*6+1
    print(f"13 hits starting at {b}^2: last root {last}, index span {(last**2-b**2)//24}")
```
