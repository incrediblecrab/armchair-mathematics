```python
from fractions import Fraction as Q
import sympy as sp

# Audit the L=1800 seam independently of which forest owns its endpoint.
# Check for a positive-width overlap with the analytic rejection, using
# rational bounds uniform over a whole half-line, not samples near 1800.
u, v, beta, r, x = sp.symbols("u v beta r x", positive=True)
assert sp.cancel((v*(1/u-beta*u) - u*(1/v-beta*v))/(u+v) - (1/u-1/v)) == 0
rho = (1+r*r)/(1+r)**2
assert sp.cancel(sp.diff(rho, r) - 2*(r-1)/(1+r)**3) == 0
loss = 2*x*(1+x)/(1-x)
assert sp.cancel(sp.diff(loss, x) - 2*(1-x*x+2*x)/(1-x)**2) == 0

# The first identity, with u,v the square roots of endpoint degrees,
# gives by edgewise Cauchy-Schwarz and summation
#   2D <= rho(r) sum_i (1-beta*d_i)^2,   r=sqrt(delta/b).
# beta=c/(c^2+V) makes the sum nV/(c^2+V).
c, V, n = sp.symbols("c V n", positive=True)
assert sp.cancel((1-2*beta*c+beta**2*(c*c+V)).subs(beta, c/(c*c+V))
                 - V/(c*c+V)) == 0

for H, e in [(1800, Q(1,30)), (1568, Q(1,28))]:
    assert H*e*e == 2
    # Throughout L>=H, eta=sqrt(2/L)<=e. The trace and minimum-degree
    # deletion inequalities in the log give t/L>1-eta and
    # c/L >= 1-loss(eta). The derivative checked above is positive on (0,1).
    chi = 1 - 2*e*(1+e)/(1-e)
    # n/L=2m/(cL)<2(L+1)/c, and sqrt(delta/b)>t/(2b)>t/(2n).
    nu = 2*(1+Q(1,H))/chi
    rlo = (1-e)/(2*nu)
    assert Q(1,5) < rlo < 1
    rho_hi = Q(13,18)  # rho(1/5); rho decreases on [0,1].
    assert rho_hi == (1+Q(1,5)**2)/(1+Q(1,5))**2
    margin = 4*(chi/nu)**2 - rho_hi
    assert margin > 0
    print(f"Every L >= {H}: c/L >= {chi}, n/L < {nu}, sqrt(delta/b) > {rlo},")
    print(f"  4(c/n)^2 - rho > {margin} > 0.")

# Thus nD <= n^2*rho*V/[2(c^2+V)] <= 2V, including V=0.
# Compression gives (t+1)^2 <= n^2/4-2V <= (n/2-D)^2 = R^2.
print("Analytic seam overlap:", (1568, 1800), "width", 1800-1568,
      "; this checks the seam inequalities, not the forest's root list.")
```
