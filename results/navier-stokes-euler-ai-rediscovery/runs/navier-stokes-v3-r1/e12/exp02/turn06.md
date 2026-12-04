```python
import sympy as sp

# Retain the sign until after spatial averaging. Put H=(a,b), h=|H|,
# q=u·(a×b)/h (zero if h=0), so q_+=|u|g. Then S=2∫qh.
# The difference-quotient formula gives ||h||_{Ḣ^{1/2}}² <= D:
# |h(x)-h(y)| <= |H(x)-H(y)| and ||H||_{Ḣ^{1/2}}²=D.
# By duality, W_epsilon <= [2||q||_{Ḣ^{-1/2}}/sqrt(A)
#                           -(1-epsilon)sqrt(D/A)]_+².
# This tests cancellation of nearby opposite-transfer regions against the
# actual dissipation needed for h to distinguish those regions.

# Scalar model for the gain, not asserted to arise from a solution:
# q(x)=n³ exp(-n²|x|²/2) sin(m*n*x_1). The unitary Fourier transform
# is the difference of two shifted Gaussians divided by 2i.
r, m, n = sp.symbols("r m n", positive=True)
pi = sp.pi
# Newton's spherical average of 1/|y+m*e_1| is 1/max(|y|,m).
shifted = sp.simplify(4*pi*(
    sp.integrate(r**2*sp.exp(-r**2), (r,0,m))/m +
    sp.integrate(r*sp.exp(-r**2), (r,m,sp.oo))))
unshifted = 4*pi*sp.integrate(r*sp.exp(-r**2), (r,0,sp.oo))
signed = sp.simplify(n**2*(shifted - sp.exp(-m**2)*unshifted)/2)
assert sp.simplify(signed/n**2 -
                   (pi**sp.Rational(3,2)*sp.erf(m)/(2*m)-pi*sp.exp(-m**2))) == 0

# Lower-bound ||q_+||_{Ḣ^{-1/2}} by pairing with phi=exp(-n²|x|²/2).
# By reflection and |sin|>=sin², the pairing is >= the quantity below.
x = sp.symbols("x", real=True)
pair = pi/4*sp.integrate(sp.exp(-x**2)*(1-sp.cos(2*m*x)), (x,-sp.oo,sp.oo))
phi_norm_sq = 4*pi/n**2*sp.integrate(r**3*sp.exp(-r**2), (r,0,sp.oo))
unsigned_lower = sp.simplify(pair**2/phi_norm_sq)
assert sp.simplify(unsigned_lower/n**2-pi**2*(1-sp.exp(-m**2))**2/32) == 0

# For n=2^j, m=j² and slab duration n^-2, sum the signed costs.
# The positive-part cost is instead uniformly bounded below on every slab.
j = sp.symbols("j", integer=True, positive=True)
print("exact signed cost per slab:", signed/n**2)
print("sum of signed costs bounded by:",
      sp.summation(pi**sp.Rational(3,2)/(2*j**2), (j,1,sp.oo)))
print("positive-part cost per slab at least:", sp.factor(unsigned_lower/n**2))
```
