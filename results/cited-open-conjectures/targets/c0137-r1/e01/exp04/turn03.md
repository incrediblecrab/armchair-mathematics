```python
from itertools import product
from sympy import Poly, cyclotomic_poly, symbols

x = symbols("x")

# If the proposed block lifts to an integer divisor G of F, then G(0)=1
# and G is reciprocal mod 2. Set W=(N/G)*reverse(G). Thus W=N mod 2,
# W(0)=-2, W is monic, and W(x)W(1/x)=N(x)N(1/x).
# The constant Laurent coefficient (sum of squares) is 8. The constant
# term and four required odd coefficients already account for all 8.
# This leaves only the signs at q,q+1,p unknown.
rows = []
for a, b, c in product((-1, 1), repeat=3):
    at_plus_one = -2 + a + b + c + 1
    at_minus_one = -2 - a + b - c + 1
    # At lag p only (p,0) contributes: (p+1,1) has zero coefficient.
    lag_p = -2*c
    rows.append(((a, b, c), at_plus_one, at_minus_one, lag_p))

endpoint_matches = [s for s, u, v, t in rows if (u, v) == (0, 0)]
all_matches = [s for s, u, v, t in rows if (u, v, t) == (0, 0, -2)]
print("Sign triples at (q,q+1,p) surviving W(1)=W(-1)=0:", endpoint_matches)
print("Also surviving the lag-p coefficient:", all_matches)
assert all_matches == [(-1, 1, 1)]  # W=N forces G=reverse(G)

# Check the uniform support calculation independently on the starting pair
# and tie its short Hensel obstruction directly to the cyclotomic sum.
p, q, r = 277, 271, 3
F = Poly(cyclotomic_poly(p, x) + cyclotomic_poly(2*q, x), x, domain="ZZ")
N = F * Poly(x*x-1, x, domain="ZZ")
def lag(A, k):
    return sum(A.nth(i)*A.nth(i+k) for i in range(A.degree()-k+1))
assert (lag(N, 0), lag(N, p)) == (8, -2)
for (a, b, c), u, v, t in rows:
    W = Poly(x**(p+1) + c*x**p + b*x**(q+1) + a*x**q - 2, x)
    assert (W.eval(1), W.eval(-1), lag(W, p), lag(W, 0)) == (u, v, t, 8)

G16 = Poly(x**4 + 12*x**3 + 11*x**2 + 10*x + 5, x, domain="ZZ")
assert all(v % 16 == 0 for v in N.rem(G16).all_coeffs())
print("Seed: quartic lift mod 16:", G16.as_expr(), "; constant:", G16.nth(0))
print("Seed: gcd(F,x^(2r)-1) =", F.gcd(Poly(x**(2*r)-1, x)).as_expr())
```
