```python
from math import isqrt
import sympy as s

# Determine the ordered positive root classes directly from x^2 = 1 mod 24.
residues = [x for x in range(24) if x*x % 24 == 1]
offsets = [x for x in residues if x < 6]
assert residues == [x for x in range(24) if x % 6 in offsets]
print("Root residues mod 24:", residues, "; ordered roots: 6t +", offsets)

h, t, u = s.symbols("h t u", integer=True, nonnegative=True)

def span(p, j, t):
    # m = 2h+p roots; first root has zero-based rank 2t+j.
    carry, last = divmod(j + p - 1, 2)
    x = 6*t + offsets[j]
    y = 6*(t + h + carry) + offsets[last]
    return s.factor((y*y - x*x) / 24)

for p in (0, 1):
    b = span(p, 0, 0)
    print(f"m=2h+{p}, h>={1-p}: b_m={b}")
    for j in (0, 1):
        W = span(p, j, t)
        delta = s.expand(W - b)
        step = s.factor(W.subs(t, t+1) - W)
        # Shift h to its least admissible value. Nonnegative coefficients
        # then certify W >= b_m for every admissible h,t, not just a sample.
        cert = s.Poly(delta.subs(h, u + 1-p), u, t)
        assert all(c >= 0 for c in cert.coeffs())
        print(f"  start=6t+{offsets[j]}: W-b_m={delta}; "
              f"at t=0: {delta.subs(t, 0)}; increment per shift: {step}")

# Independent boundary check using the paper's term-by-term definition.
for N in (53, 57, 58):
    counts = [sum(isqrt(v)**2 == v for v in range(a, a+24*N, 24))
              for a in (1, 25)]
    print(f"N={N}: Q(N;24,1)={counts[0]}, Q(N;24,25)={counts[1]}")
```
