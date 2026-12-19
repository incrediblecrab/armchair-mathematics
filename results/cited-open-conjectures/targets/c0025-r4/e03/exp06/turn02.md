```python
from fractions import Fraction as Q
from math import prod

# Uniform tail check for the same two line actions.
# A_n = 2^(-n) / prod_{i=1}^n (1-(-2)^(-i)) by the unitary unipotent count.
# Thus (1-x/2) A(x) = A(-x/2), giving u=1/A by the recurrence below.
def inverse_coeffs(n):
    u = [Q(1)]
    for k in range(1, n + 1):
        u.append(u[-1] * Q((-1)**k, 2**k - (-1)**k))
    return u

u = inverse_coeffs(5)
p = u[:5]
# After u_5 successive absolute coefficient ratios are at most 1/63.
tail = abs(u[5]) * Q(63, 62)
assert tail < Q(1, 30000) and sum(map(abs, p)) + tail < Q(3, 2)

def multiply(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i+j] += v*w
    return c

def determinant_product(r):
    f = {(0, 0): Q(1)}
    for j in range(3):
        h = {}
        for (n, e), v in f.items():
            for k, w in enumerate(r):
                key = (n+k, (e+j*k) % 3)
                h[key] = h.get(key, Q(0)) + v*w
        f = h
    return f

def filtered(f, d):
    return sum(v for (n, e), v in f.items() if n < d) + 3*f.get((d, 0), 0)

# In the nonsingular case keep only empty partitions and single blocks of
# lengths 2..5. This positive class subtotal can certify a lower bound.
for action, b in [
    ("isotropic", [Q(1), Q(1, 3)]),
    ("nonsingular", [Q(1), Q(0)] + [Q(1, 3*2**(k-1)) for k in range(2, 6)])
]:
    assert sum(b) <= Q(4, 3)
    f = determinant_product(multiply(b, p))
    last = max(n for n, e in f) + 1
    assert filtered(f, last) == (sum(b) * sum(p))**3
    # From last onward the filtered polynomial value is constant.
    low, dmin = min((filtered(f, d), d) for d in range(10, last+1))
    # Each exact or approximate local factor has l1 norm <= 2.
    # Three-factor telescoping costs 3*2^2; the determinant filter costs 3.
    error = 3 * 3 * 2**2 * sum(b) * tail
    print(action, "checked d=10..", last, "then constant; minimum at", dmin,
          "polynomial minimum =", low, "error <=", error,
          "uniform lower bound =", low-error, "> 2/5:", low-error > Q(2, 5))
    assert error < Q(1, 625) and low - error > Q(2, 5) > Q(89, 325)
```
