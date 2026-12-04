```python
from fractions import Fraction
from math import isqrt
import sympy as sp

k, y = sp.symbols("k y", positive=True)
# Compact placement, even L, y = sqrt(h+2).
F = sp.sqrt(k)*y + (sp.sqrt(2)-2*sp.sqrt(k))/y + (k-1)/y**2 - 2
P = sp.expand(y**3 * sp.diff(F, y))
assert sp.simplify(P - (sp.sqrt(k)*y**3 + (2*sp.sqrt(k)-sp.sqrt(2))*y - 2*(k-1))) == 0
print("At k=3,h=1: margin =", sp.simplify(F.subs({k: 3, y: sp.sqrt(3)})),
      "; derivative numerator =", sp.simplify(P.subs({k: 3, y: sp.sqrt(3)})))

# P is strictly increasing in y for k>=3. Bracket its zero at integer h,
# then compare the two candidate margins by exact rational enclosures.
S = 10**32
def root_floor(p):
    return isqrt(p*S*S)

def derivative_sign(k, h):
    d = h+2
    a, b = root_floor(k*d), root_floor(2*d)
    lo = (h+4)*a - (b+1) - 2*(k-1)*S
    hi = (h+4)*(a+1) - b - 2*(k-1)*S
    assert hi < 0 or lo > 0
    return 1 if lo > 0 else -1

def margin_interval(k, h):
    d = h+2
    v = h*root_floor(k*d) + root_floor(2*d) + (k-1-2*d)*S
    return Fraction(v, d*S), Fraction(v+h+1, d*S)

for m in (10, 100, 1000, 10**6):
    K = 2*m**3
    a, b = 1, 2
    assert derivative_sign(K, a) < 0
    while derivative_sign(K, b) < 0:
        a, b = b, 2*b
    while b-a > 1:
        c = (a+b)//2
        if derivative_sign(K, c) < 0:
            a = c
        else:
            b = c
    A, B = margin_interval(K, a), margin_interval(K, b)
    assert A[1] < B[0] or B[1] < A[0]
    h, I = (a, A) if A[1] < B[0] else (b, B)
    # Display a certified integer bound for the optimal absolute margin.
    q = I[0].numerator // I[0].denominator
    assert q < I[0] <= I[1] < q+1
    print(f"k={K}: unique optimal h={h} (leading prediction {2*m}); "
          f"{q} < margin < {q+1} (leading prediction {3*m*m})")
```
