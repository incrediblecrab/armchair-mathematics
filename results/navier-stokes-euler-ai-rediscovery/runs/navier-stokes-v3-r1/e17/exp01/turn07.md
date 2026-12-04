```python
import sympy as s

Q = s.Rational
r = s.symbols("r", positive=True)

# F(r) = [sinc(r/3) q(r)]^2, where q is the Fourier transform
# (radian convention) of a radial smooth probability density on B(0,1/6).
# sinc(r/3) is the transform of uniform probability on the sphere of radius 1/3.
assert 2 * (Q(1, 3) + Q(1, 6)) == 1
# cos(u) >= 1-u^2/2 gives this lower bound for F on [0,2].
Flo = ((1 - Q(2, 3)**2 / 2) * (1 - Q(2, 6)**2 / 2))**2
assert Flo > Q(1, 2)

# a(x)=F(|x|), h(y,z)=F(r), b=(0,-z*h,y*h), |d|=r*h^2.
# F <= min(1,9/r^2). Integrate this majorant, keeping pi exact.
a4 = 2 * (3 + s.integrate((9/r**2)**4, (r, 3, s.oo)))
d2 = 2*s.pi * (s.integrate(r**3, (r, 0, 3)) +
                s.integrate(r**3 * (9/r**2)**4, (r, 3, s.oo)))
assert a4 == Q(48, 7) < 3**2
assert d2 == 81*s.pi and 81*4 <= 18**2

# S = infinite-horizon trial L^5 norm per unit amplitude.
# Use |x|<=1 for a and 1<=r<=2 for b.
S5lo = 16/(75*s.pi) * (2*Q(1, 2)**5) * (3*s.pi*Q(1, 2)**5)
assert S5lo == Q(1, 800) > Q(1, 4)**5
AKmax = Q(17, 128)*4  # A=17/(128*K*S)
assert AKmax == Q(17, 32)

n, N = 5, 7
assert max((n+1)**2+1, 2**2+2**2) < N**2 < (2*n-2)**2
# The high radial vector is longitudinal in transverse Fourier variables.
# Leray retains at least this fraction of its squared L^2 mass.
keep = Q((2*n-2)**2, (2*n-2)**2 + 2**2)
assert keep == Q(16, 17)

# Unit-frequency time-kernel mass: integrate t^(-9/14) on (0,1)
# and exp(-5t/7) on (1,infinity), enlarging the latter to (0,infinity).
mass = Q(14, 5) + Q(7, 5)
assert mass**7 < 3**10  # L^(10/7) norm < 3
slabs_upper = Q(17, 16)**5
assert 1 < slabs_upper * Q(10, 11) < slabs_upper < 2

# R <= A^2 * 3 * 18 / sqrt(32); delta <= 3 R / sqrt(7).
# Round the square roots down to 5 and 2, respectively.
budget = 32 * Q(3, 2) * Q(3*18, 5) * AKmax**2 / 7200
assert budget == Q(2601, 128000) < Q(1, 48)
print("S^5 >=", S5lo, "; discarded projected mass fraction >=", keep)
print("radius =", N, "; slabs = 2; 32 K delta <=", budget)
```
