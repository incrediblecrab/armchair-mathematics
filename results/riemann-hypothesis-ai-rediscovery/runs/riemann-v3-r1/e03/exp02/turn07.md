```python
from fractions import Fraction as Q
from math import factorial
from mpmath import mp, iv

# One actual zeta disk: count both zeros on one contour and bound their
# discriminant without isolating either zero or assuming RH.
mp.dps, iv.dps = 45, 35
T, r, d = Q(27863, 250), Q(49, 100), Q(169, 400)
def rat(ctx, x):
    return ctx.mpf(x.numerator) / x.denominator

# Floating point is used only to choose rational comparison coefficients.
# F(u) = zeta(1/2+i(T+u)); q(u) = a*exp(b*u)*(u^2-d^2).
s0 = mp.mpc(mp.mpf(1)/2, rat(mp, T))
f0 = mp.zeta(s0)
a0 = -f0 / rat(mp, d)**2
b0 = mp.j * mp.diff(mp.zeta, s0) / f0
scale = 10**7
def rounded(z):
    x, y = (int(mp.nint(c*scale)) for c in (z.real, z.imag))
    return (x, y), iv.mpc(iv.mpf(x)/scale, iv.mpf(y)/scale)
ai, a = rounded(a0)
bi, b = rounded(b0)
print("T,r,d:", T, r, d, "a,b numerator pairs, denominator:", ai, bi, scale)

# Euler--Maclaurin through B16, with cutoff N=64. On the disk Re(s)>0
# and |s+k|<128 for 0<=k<=15. The periodic Bernoulli bound divided
# by 16! is <4/6^16. Integrating x^(-Re(s)-16) gives the first error.
# For n<64 expand exp(-iu log n) through degree 24; |u log n|<3.
N, K = 64, 24
error = Q(4*N, 15*3**16) + Q(N*21*3**25, factorial(25))
assert error < Q(1, 10**6)
eps = rat(iv, error)
J = iv.mpc(0, 1)
S = iv.mpc(iv.mpf(1)/2, rat(iv, T))
R, D = rat(iv, r), rat(iv, d)
logN = iv.log(iv.mpf(N))
c = [iv.mpc(0) for _ in range(K+1)]
for n in range(1, N):
    ell = iv.log(iv.mpf(n))
    term = iv.exp(-S*ell)
    for k in range(K+1):
        c[k] = c[k] + term
        term = term*(-J*ell)/(k+1)

bernoulli = [Q(1,6), -Q(1,30), Q(1,42), -Q(1,30), Q(5,66),
             -Q(691,2730), Q(7,6), -Q(3617,510)]
bc = [rat(iv, v/factorial(2*j)) for j, v in enumerate(bernoulli, 1)]

def bounds(k, n):
    theta = iv.mpf([k, k+1])*(2*iv.pi/n)
    u = iv.mpc(iv.cos(theta), iv.sin(theta))*R
    s = S + J*u
    val = c[-1]
    for v in reversed(c[:-1]):
        val = val*u + v
    tail = N/(s-1) + iv.mpf(1)/2
    rise = iv.mpc(1)
    for j in range(1, 16):
        rise = rise*((s+(j-1))/N)
        if j % 2:
            tail = tail + rise*bc[(j-1)//2]
    val = val + iv.exp(-s*logN)*tail
    model = a*iv.exp(b*u)*(u*u-D*D)
    return abs(val-model)+eps, abs(model)

etas = [Q(1,4), Q(1,3), Q(9,20)]
stack = [(k, 64) for k in range(64)]
pieces, worst, total_angle = 0, 0, Q(0)
while stack:
    k, n = stack.pop()
    err, mag = bounds(k, n)
    for j, eta in enumerate(etas if n < 2048 else etas[:]):
        if err < mag*rat(iv, eta):
            pieces += 1
            worst = max(worst, j)
            total_angle += Q(1, n)
            break
    else:
        if n >= 16384:
            raise ArithmeticError(f"Uncertified arc {k}/{n}: error {err}, |q| {mag}")
        stack.extend([(2*k, 2*n), (2*k+1, 2*n)])
assert total_angle == 1

# Rouche gives p0=2. On the contour log(F/q) has a periodic principal
# branch of modulus <= -log(1-eta) < L. Integration by parts in the
# argument principle gives |p_j(F)-p_j(q)| <= j*r^j*L, j=1,2.
eta, L = etas[worst], [Q(3,10), Q(1,2), Q(3,5)][worst]
assert sum(L**j/factorial(j) for j in range(5)) > 1/(1-eta)
lower = 4*d*d - r*r*(4*L+L*L)
assert lower > 0
print("Certified arcs:", pieces, "max |F/q-1| <", eta)
print("p0 = 2; Re(2*p2-p1^2) >", lower)
```
