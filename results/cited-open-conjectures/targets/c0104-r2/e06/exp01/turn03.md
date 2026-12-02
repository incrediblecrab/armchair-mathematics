```python
from fractions import Fraction as Q
from itertools import permutations
import sympy as sp

# Exact pointwise expansion at a=b=1/N, where (8.1) is (2+s/N)^(N+s-1).
# The constant and affine terms in s cancel against the diagonal product.
def logcoef(s, k):
    return (Q((-1)**k * s**(k+1), (k+1)*2**(k+1))
            + Q((-1)**(k+1) * (s-1)*s**k, k*2**k))

jet = [Q(0) for _ in range(8)]
parity = [[Q(0), Q(0)] for _ in range(2)]
for p in permutations(range(4)):
    odd = sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) % 2
    g = [0] + [sum(logcoef(i+p[i], k) - logcoef(2*i, k) for i in range(4))
               for k in range(1, 8)]
    v = [Q(1)]
    for k in range(1, 8):
        v.append(sum(j*g[j]*v[k-j] for j in range(1, k+1))/k)
    for k in range(8):
        jet[k] += (-1)**odd * v[k]
    for k in range(2):
        parity[odd][k] += v[k]
print("Pointwise determinant/diagonal, powers 0 through 7:", *jet)
print("Pointwise even and odd sums/diagonal, powers 0 and 1:", parity)

# F(t) = integral from 0 to t of log(1+t*V+h*(U-V)) dh, t=n/N.
# Euler-Maclaurin gives log P_n = N F(t) + analytic lower-order terms.
t, U, V = sp.symbols("t U V", positive=True)
F = ((1+t*U)*sp.log(1+t*U) - (1+t*V)*sp.log(1+t*V) - t*(U-V))/(U-V)
kappa = 1 - 1/((1+U)*(1+V))
assert sp.factor(sp.diff(F, t, 2).subs(t, 1) - kappa) == 0

# Logarithmic coefficient-extraction coordinates U=exp(c+d), V=exp(c-d).
# The limiting Cauchy phase is 4*average(log(1+exp(c)*(cosh(d)+y*sinh(d))))-2*c,
# with y uniform on [-1,1]. At d=0 its dd derivative uses average(y^2)=1/3.
c, d = sp.symbols("c d")
q = sp.exp(c)
p = q/(1+q)
phase0 = 4*sp.log(1+q)-2*c
phase_dd = 4*(p-p**2/3)
def at0(f, i=0, j=0):
    return sp.diff(f, c, i, d, j).subs({c: 0, d: 0})

Hc, Hd = at0(phase0, 2), at0(phase_dd)
Cccc, Ccdd = at0(phase0, 3), at0(phase_dd, 1)
assert at0(phase0, 1) == 0 and Hc > 0 and Hd > 0
# O(1) diagonal log-prefactor on d=0, from s=0,2,4,6.
Rc = at0(8*sp.log(1+q) + 12*p, 1)

A = 12*kappa.subs({U: sp.exp(c+d), V: sp.exp(c-d)})**6
A0, Ac, Acc, Add = (at0(A, i, j) for i,j in [(0,0), (1,0), (2,0), (0,2)])
assert A0 == jet[6] and all(x == 0 for x in jet[:6])
# Gaussian contraction in the ratio of the two Cauchy integrals.
transfer = -(Acc/Hc + Add/Hd)/2 + Ac/Hc*((Cccc/Hc + Ccdd/Hd)/2 - Rc)
print("Hcc,Hdd,Sccc,Scdd,Rc:", Hc, Hd, Cccc, Ccdd, Rc)
print("Exact leading limit:", A0)
print("Relative 1/N correction: pointwise, extraction, combined:",
      jet[7]/A0, transfer/A0, (jet[7]+transfer)/A0)

# Compare the correction with certified intervals from the exact integer
# extractions in run 1; these bounds do not use a floating-point ratio.
L = Q(2187, 1024)
for N, f in [(32, 906831967), (64, 1387983930), (96, 1601357875), (128, 1720453368)]:
    lo, hi = Q(f, 10**9), Q(f+1, 10**9)
    def slope(r):
        return 2*N*(r-L)/(r+L)
    print("N, lower and upper millionths of 2N(R-L)/(R+L):",
          N, (10**6*slope(lo))//1, -((-10**6*slope(hi))//1))
```
