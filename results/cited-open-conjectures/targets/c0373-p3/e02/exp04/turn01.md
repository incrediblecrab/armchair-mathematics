```python
import sympy as s
from itertools import combinations

n, t = s.symbols("n t")

# Hook-length formula for shape (n - sum(tail), *tail).
def dimension(tail):
    d, q = sum(tail), len(tail)
    h = [n - d + q] + [v + q - i for i, v in enumerate(tail, 1)]
    return s.factor(s.ff(n, d - q) * s.prod(a - b for a, b in combinations(h, 2))
                    / s.prod(s.factorial(b) for b in h[1:]))

tails = [[()], [(1,)], [(2,), (1, 1)], [(3,), (2, 1), (1, 1, 1)]]
end, x, y, z = [s.expand(sum(dimension(p)**2 for p in group)) for group in tails]
assert end == 1
B = s.expand(y*y - x*z)
C = s.expand(x*x - y)

# Each line gives D and the ascending coefficients of D*f(shift+t).
# Strictly positive coefficients certify f(n)>0 for every n >= shift.
def certificate(label, f, shift):
    D, p = s.Poly(f.subs(n, shift + t), t, domain=s.QQ).clear_denoms()
    coeffs = p.all_coeffs()[::-1]
    print(label, "shift =", shift, "D =", D, "coefficients =", coeffs)
    assert all(c > 0 for c in coeffs)

certificate("C", C, 6)
certificate("B", B, 6)
certificate("C^2 - 3B", C*C - 3*B, 6)
certificate("5y - 2x^2", 5*y - 2*x*x, 221)

R0, R1 = x*x/y, C*C/B
print("R0, R1 at n=221:", R0.subs(n, 221), R1.subs(n, 221))
print("R0, R1 limits:", s.limit(R0, n, s.oo), s.limit(R1, n, s.oo))
```
