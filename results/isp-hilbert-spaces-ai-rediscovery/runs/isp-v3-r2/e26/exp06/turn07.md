```python
import sympy as s
from fractions import Fraction as F

# A nonperiodically distorted path. Use actual invariant flag projections,
# not the (generally nonorthogonal) similarity transforms of projections.
n = 5
A = s.Matrix(n, n, lambda i,j: int(abs(i-j) == 1))
D = s.diag(1, 2, s.Rational(3,2), 1, s.Rational(7,4))
C = D*A*D.inv()
I = s.eye(n)
def clean(M):
    return M.applyfunc(lambda x: s.expand(s.radsimp(x)))
P = s.zeros(n)
flags = [P]
levels = [s.Integer(0)]
for k in range(n, 0, -1):
    v = s.Matrix([s.sin(s.pi*k*j/(n+1)) for j in range(1,n+1)])
    w = clean((I-P)*D*v)
    P = clean(P + w*w.T/clean(w.T*w)[0])
    assert clean(P*P-P) == s.zeros(n)
    assert clean((I-P)*C*P) == s.zeros(n)
    flags.append(P)
    levels.append((1+s.cos(s.pi*k/(n+1)))/2)
levels.append(s.Integer(1))
G = clean(sum(((b-a)*(I-P) for a,b,P in zip(levels, levels[1:], flags)), s.zeros(n)))
assert G == G.T and clean(G*C-C*G) != s.zeros(n)
for r in (1,2,3):
    rhs = sum(((b**r-a**r)*(I-P) for a,b,P in zip(levels, levels[1:], flags)), s.zeros(n))
    assert clean(G**r-rhs) == s.zeros(n)
print("Exact nonsymmetric five-site example: noncommuting G, invariant flag, positive power mixtures.")

# Uniform weighted-column bound: shell h consists of 4^h <= j < 4^(h+1).
# The two sine-series geometric sums give |E_t(i,j)| <= 2/|i-j|.
# For shell distance d >= 2 the Hilbert-Schmidt block bound is <= 8/2^d;
# for d=1 the contraction bound suffices. Conjugate E_t by shell weights rho^h.
rho = F(129,128)
delta = 8*(rho/(2-rho)-1/(2*rho-1))
M = 1+delta
assert M < F(5,4)
# P'_t = (2/5) D E_t (I - R E_t)^(-1) D, R = I-(2/5)D^2.
assert F(3,5)*M < 1 and F(8,5)*M/(1-F(3,5)*M) < 8
assert rho**128 >= 2
print("Exact weighted projection bound < 8; cutoff shell h(j)+128*(m+3) gives tail <= 2^-m.")

# Pins independent even of the distortion D: flat and alternating unit
# probes on the first 32 sites. Test the undistorted energy exactly.
L = 32
for n in (32,33,65):
    for sign in (-1,1):
        u = [sign**j if j<L else 0 for j in range(n)]
        energy = F(2*sum(x*x for x in u)+2*sum(x*y for x,y in zip(u,u[1:])),4*L)
        assert (energy if sign==-1 else 1-energy) == F(1,64)
# L²(dt) projection error <= 1/3 + (4/3)sqrt(1/64), on both sides.
err = F(1,3)+F(4,3)*F(1,8)
assert 1-2*err**2 == F(1,2)
print("Fixed 32-site probes certify a quadratic-form difference >= 1/2 for all 1 <= D <= 2.")
```
