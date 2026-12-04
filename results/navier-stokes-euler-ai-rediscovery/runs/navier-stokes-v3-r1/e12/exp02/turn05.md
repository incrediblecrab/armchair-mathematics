```python
import sympy as sp

# A spatial test for the same positive overlap g:
# K(g) = sup_x integral g(y)/(2*pi^2*|x-y|^2) dy.
# On {g>0}, Schur with weight sqrt(g) bounds sqrt(g)|D|^-1 sqrt(g)
# on L2 by K(g). Factoring gives integral g|v|^2 <= K(g)|||D|^(1/2)v||_2^2.
# Apply to u and separately to a,b; weighted Cauchy gives S_+ <= 2 K(g) sqrt(AD).
# Thus this test charges thickness as well as volume, without a preferred axis.

pi = sp.pi
s, L, b = sp.symbols("s L b", positive=True)
# E = ellipsoid with semiaxes L,L,w, where b^2=(L/w)^2-1.
# For g=1_E the potential is maximized at the center: at each fixed height,
# centering the transverse offset increases the integral of a decreasing radial
# kernel over a disk. Then at each fixed transverse position, centering the
# axial offset increases the integral of an even decreasing kernel over an interval.
# In polar coordinates the radial Jacobian cancels the inverse-square kernel.
rho = L/sp.sqrt(1+b**2*s**2)  # s = absolute axial direction cosine
K = sp.simplify(4*pi/(2*pi**2)*sp.integrate(rho, (s, 0, 1)))
assert sp.simplify(K - 2*L*sp.asinh(b)/(pi*b)) == 0

# This upper estimate is sharp to a factor 16 for the scalar trace operator:
# test sqrt(g)|D|^-1 sqrt(g) on 1_E. For x in E/2, x+E/2 lies in E,
# giving a kernel integral >= K/2 on a subset of volume |E|/8.

# Dyadic slab model, not an NS solution: g=n^2 on E for time n^-2,
# with transverse radius n^-1/2 and axial radius n^-3/2.
n = sp.symbols("n", positive=True)
L0, w0 = n**(-sp.Rational(1,2)), n**(-sp.Rational(3,2))
vol = 4*pi*L0**2*w0/3
weak_cost = sp.simplify(n**2*vol**sp.Rational(2,3))
energy_cost = sp.simplify(n**2*vol)  # time integral of ||g||_2^2
# For unit plane normal e, the largest section is central and has area
# pi*L^2*w / |diag(L,L,w)e|, so even the best choice of plane costs:
best_plane_cost = sp.simplify(n**2*pi*L0*w0)
k_cost = sp.simplify(n**2*K.subs({L:L0, b:sp.sqrt(n**2-1)})**2)
assert sp.simplify(weak_cost/(4*pi/3)**sp.Rational(2,3) - n**sp.Rational(1,3)) == 0
assert best_plane_cost == pi
assert sp.simplify(energy_cost - 4*pi/(3*sp.sqrt(n))) == 0
assert sp.simplify(k_cost - 4*n*sp.asinh(sp.sqrt(n**2-1))**2/(pi**2*(n**2-1))) == 0
# For n>=2, asinh(sqrt(n^2-1))=log(n+sqrt(n^2-1)) <= log(2n)
# and n^2-1 >= 3n^2/4. The resulting dyadic series is explicit.
j = sp.symbols("j", integer=True, positive=True)
majorant_sum = sp.summation((j+1)**2/2**j, (j, 1, sp.oo))*16*sp.log(2)**2/(3*pi**2)
print("weak-L3 slab cost:", weak_cost)
print("best plane slab cost:", best_plane_cost)
print("L2-squared slab cost:", energy_cost)
print("inverse-square potential slab cost:", k_cost)
print("sum of potential costs, n=2^j, bounded by:", majorant_sum)
```
