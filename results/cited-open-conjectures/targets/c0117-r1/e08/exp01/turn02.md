```python
from sympy import symbols, expand, cancel, Poly

t = symbols("t", nonnegative=True)
k = t + 2
L = k**2 * (k-1)**2

# The second box has one angle displaced by theta, with this cosine.
c = 1 - 3*k/(8*(k-1))
assert cancel((k-1)**2 + 1 + 2*(k-1)*c - (k**2 - 3*k/4)) == 0

# Moving each angle by at most 1/(8k) moves |tr U|^2 by at most k/4.
hi_min = k**2 - k/4
lo_min, lo_max = k**2-k, k**2-k/2
assert expand(hi_min - lo_max - k/4) == 0
assert cancel(hi_min*lo_min/L - (4*k-1)/(4*(k-1))) == 0

# Universal inequalities used to convert the rational certificate to a cone.
for expr in ((k+2)**4 - 64*k**2, 9*k**2 - (8*k**2+4)):
    coeff = Poly(expand(expr), t).all_coeffs()
    assert all(x >= 0 for x in coeff)
    print("nonnegative polynomial at k=2+t:", expand(expr))

def first_box_certificate(k):
    # Each box has probability >= (64*k^2)^(-k^2).
    # Opposite-box orders cancel the factor 1/2 in H_s.
    target = 16*k*k * (64*k*k)**(2*k*k)
    a, b = 4*k-1, 4*(k-1)
    def wins(e):
        return pow(a, e) > target * pow(b, e)
    lo, hi = 0, 1
    while not wins(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if wins(mid):
            hi = mid
        else:
            lo = mid
    assert not wins(hi-1) and wins(hi)
    return 1+hi

print("width k | first s certified by the uniform Weyl-box bound")
for width in (2, 3, 4, 5, 8, 9, 10, 16, 20):
    print(width, first_box_certificate(width))
```
