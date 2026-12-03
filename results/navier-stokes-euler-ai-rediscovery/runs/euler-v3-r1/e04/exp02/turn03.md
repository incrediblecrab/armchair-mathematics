```python
import sympy as s

# Redistribute squared swirl on an annulus in the normal plane of the unit
# circle: Delta(W^2) = chi(ell) cos(2*phi). A positive background W makes
# both signs possible, without changing velocity on the circle itself.
phi = s.symbols("phi", real=True)
ell, delta = s.symbols("ell delta", positive=True)
a, b = ell*s.cos(phi), ell*s.sin(phi)
mode = s.cos(2*phi)
I = 2*(b*b-a*a)/(a*a+b*b)**2
period = (phi, 0, 2*s.pi)

# Exact kinetic-energy change vanishes, including the cylindrical Jacobian.
energy_moment = s.integrate((1+delta*a)*mode, period)
assert energy_moment == 0

# In the pressure integral the rho in the volume cancels the 1/rho
# in the averaged swirl Hessian. Include the Newton factor 1/(4*pi).
pressure_moment = s.simplify(s.integrate(
    s.trigsimp(s.expand_trig(I*mode))*ell/(4*s.pi), period))
assert pressure_moment == -1/(2*ell)
print("exact energy angular moment:", energy_moment)
print("limiting radial-pressure change per chi(ell) d ell:", pressure_moment)

# The disjoint dyadic shells can have vanishing amplitude but growing
# total signed pressure; energy cancellation holds on each shell separately.
N = s.symbols("N", integer=True, positive=True)
amp = 1/s.sqrt(N)
print("N-shell amplitude:", amp, " accumulated leading factor:", s.simplify(N*amp))
```
