```python
import sympy as s

# Observation point (r,0,0), source (rho*cos(theta),rho*sin(theta),z).
# For pure swirl, this is 4*pi*D²Gamma[e_theta,e_theta] off the source.
r, c, z = s.symbols("r c z", real=True)
rho = s.symbols("rho", positive=True)
a = rho**2 + z**2
q2 = a + r**2 - 2*r*rho*c
kernel = (3*r**2*(1-c**2) - q2) / q2**s.Rational(5, 2)

def circle_mean(poly):
    ans = 0
    for (k,), coeff in s.Poly(poly, c).terms():
        if k % 2 == 0:
            ans += coeff * s.binomial(k, k//2) / 2**k
    return s.factor(ans)

for k in range(5):
    m = circle_mean(s.diff(kernel, r, k).subs(r, 0))
    print(f"angular mean of radial derivative {k} at the axis:", m)
    if k == 2:
        assert s.simplify(m - 3*(4*z**2-rho**2)/(2*a**s.Rational(7,2))) == 0
    if k % 2:
        assert m == 0
```
