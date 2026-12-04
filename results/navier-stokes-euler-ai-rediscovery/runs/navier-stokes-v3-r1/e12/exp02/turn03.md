```python
import sympy as sp

# Test a level-set refinement: M = sup_lambda lambda |{g>lambda}|^(1/3).
# Rearrangement gives g*(r) <= M/(|B_1|^(1/3) r). Compute the Hardy
# constant for bounding the resulting weighted quadratic forms of u and (a,b).
pi = sp.pi
r, s, t = sp.symbols("r s t", positive=True)
V = 4*pi/3
radial = sp.integrate(4*pi*r**2/(r**2+s**2)**2, (r, 0, sp.oo))
beta = sp.integrate(1/sp.sqrt(t*(1-t)), (t, 0, 1))
assert sp.simplify(radial - pi**2/s) == 0 and beta == pi

# Feynman parametrization at |x|=1: convolution of |.|^-2 with itself.
conv = sp.simplify(radial*s*beta)
# Kernel of |D|^-1 is |x-y|^-2/(2*pi^2); Schur weight |x|^-3/2 for
# |x|^-1/2 |D|^-1 |x|^-1/2 gives this upper bound on its L2 operator norm.
hardy = sp.simplify(conv/(2*pi**2))
assert hardy == pi/2
print("coefficient for S_+ <= C sqrt(AD) M:", 2*hardy/V**sp.Rational(1,3))

# Distinguish weak and strong spatial exposure on parabolic time slabs.
# Scalar level-set model only, not an assertion of Navier-Stokes realizability.
# For n>1, g(r)=a*n*min(n,1/r) on the unit ball, zero outside.
n, a, lam = sp.symbols("n a lam", positive=True)
def moment(p):
    return sp.simplify(4*pi*(
        sp.integrate((a*n**2)**p*r**2, (r, 0, 1/n)) +
        sp.integrate((a*n/r)**p*r**2, (r, 1/n, 1))))

# For a*n <= lam < a*n**2 the superlevel volume is V*(a*n/lam)^3.
# Smaller levels cannot increase the weak norm; higher levels have zero volume.
M3 = sp.simplify(lam**3 * V*(a*n/lam)**3)
assert sp.simplify(moment(2) - 4*pi*(a*n)**2*(1-2/(3*n))) == 0
assert sp.simplify(moment(3)/M3 - (1+3*sp.log(n))) == 0
j = sp.symbols("j", integer=True, positive=True)
weak_cost = sp.simplify((M3**sp.Rational(2,3)/n**2).subs(a, j**(-sp.Rational(5,6))))
assert sp.simplify(weak_cost/V**sp.Rational(2,3) - j**(-sp.Rational(5,3))) == 0
# For n=2^j the strong cost is the weak cost times (1+3*j*log(2))^(2/3).
print("normalized weak slab cost:", weak_cost/V**sp.Rational(2,3))
print("strong/weak cost ratio:", (1+3*j*sp.log(2))**sp.Rational(2,3))
print("strong-cost harmonic lower bound exponent:", -sp.Rational(5,3)+sp.Rational(2,3))
```
