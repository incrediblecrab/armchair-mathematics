```python
from fractions import Fraction as Q
from math import factorial
import sympy as sp

# Angle boxes: spacing d or d/2, half-width spacing/32,
# d^2 = 9/(2*k*(k^2-1)). Bound (k^2-|tr U|^2)/k.
lo = Q(3, 8) * Q(15, 16)**2 * Q(7, 8)**2
hi = Q(3, 8) * Q(17, 16)**2
assert Q(1, 4) < lo < hi < Q(1, 2) and hi/4 < Q(1, 8)
print("outer deficit/k:", lo, hi, "inner upper:", hi/4)

# Exact polynomial certificates, in z=k-2, for all k>=2.
z = sp.symbols("z")
k = z + 2
a, b, d0 = k*k-k/2, k*k-k/8, (k-1)**2
c = k*k*d0
for label, expr in [
    ("max angle difference squared <= 3", 3*2*(k*k-1)-9*k),
    ("inner spacing squared >= k^-3", 9*k*k-8*(k*k-1)),
    ("ab/c >= 1+1/k", k*a*b-(k+1)*c),
    ("b-d0 >= 1", b-d0-1),
    ("b-1 >= 1", b-2),
]:
    p = sp.Poly(expr, z)
    assert all(v >= 0 for v in p.all_coeffs())
    print(label, ":", p.as_expr())

def clog2(x):
    return (x-1).bit_length()

def cutoffs(k):
    W = (4*k)**(2*k*k)  # reciprocal lower bound for either Haar mass
    S = k*clog2(64*k*k*W*W)
    B = W*(factorial(S)+(k-1)**2)
    N = k*clog2(B)
    assert (1 << (S//k)) >= 64*k*k*W*W
    assert (1 << (N//k)) >= B
    assert (k+1)**k >= 2*k**k
    return S, N

print("t k S(k) N(t)")
for j in (2, 3, 4, 8, 12, 16, 20, 21, 22):
    print(j+1, j, *cutoffs(j), flush=True)
```
