```python
import sympy as s

# Extract the 1/n correction to G = nD/U_r^2 from the same three sums.
# Set c=k/n, d=r/n. At neighbor k+v, divide U by its reference count.
# Its ith term is z^i/i! times a product over u=0,...,i-1
# of (1+A/n)(1+B/n)/(1+F/n)^2, with z=-2d/c.
c, d, v, i, u = s.symbols("c d v i u")
z = -2*d/c
A = (2*v + i + u)/(2*c)
B = -(v+u)/d
F = (v+1+u)/c

# Only the quadratic-in-v part at order n^-2 survives the centered
# curvature. The two coefficients below are independent of u before summing.
slope = i*s.diff(A + B - 2*F, v)
quad = i*s.diff(-A**2/2 - B**2/2 + F**2, v, 2)/2
assert not (slope.has(u, v) or quad.has(u, v))

def moment(poly):
    # e^(-z) sum_i (z^i/i!) poly(i), for polynomials of degree <= 2
    p = s.Poly(poly, i)
    assert p.degree() <= 2
    return p.nth(0) + p.nth(1)*z + p.nth(2)*(z*z+z)

b_curv2 = s.factor(
    (-2*moment(quad + slope**2/2) + moment(slope)**2).subs(d, 1-c)
)
g = 2/c + 1/(1-c)
# Reference log curvature is 2 log(1+1/k) + log(1+1/r).
# Transform total log curvature C to G=n(1-exp(-C)).
gamma = b_curv2 - 1/c**2 - 1/(2*(1-c)**2) - g**2/2
c0 = 2-s.sqrt(2)
assert s.simplify(s.diff(g,c).subs(c,c0)) == 0
print("n^-2 coefficient of correction-factor log curvature:", b_curv2)
print("G leading term at Pell slope:", s.simplify(g.subs(c,c0)))
print("G coefficient of 1/n at Pell slope:", s.simplify(gamma.subs(c,c0)))
```
