```python
# Certify a full (not compressed) depth-11 residual using a rational cylinder trial.
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import math
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, cg

m, K, J = 11, 10**7, 10**5
d = 3**m
alpha = 1 + 2*math.log(2)/(3*math.log(3))
lo = F(alpha-1e-6).limit_denominator(2000)
hi = F(alpha+1e-6).limit_denominator(2000)
def cmp_alpha(r):
    return 3**(3*(r.numerator-r.denominator)) - 2**(2*r.denominator)
assert cmp_alpha(lo) < 0 < cmp_alpha(hi)

def bracket_power(x, a, scale):
    # Bound scale * x**(-a) between integers, with exact comparisons.
    p, q = a.numerator, a.denominator
    num, den = scale**q * x.denominator**p, x.numerator**p
    k = math.floor(scale*float(x)**(-float(a)))
    while k**q*den > num:
        k -= 1
    while (k+1)**q*den <= num:
        k += 1
    return k, k+1

def sqrt_up(x, scale=10**9):
    return F(math.isqrt((x.numerator*scale**2)//x.denominator)+1,scale)

# h_m = ||D_m 1||^2. The variance recursion differs from
# (2/3) sum_{j>=m} b_j^2 by at most 2^-80 here:
# eps_j <= 2^-100, g_j <= 1, |q_j| <= sum_{k>=m}|b_k| < 3.
# Convexity bounds the sum by the integral starting at m+1/2.
delta = 2*lo-1
_, z = bracket_power(F(2*m+1,2), delta, 10**10)
hupper = F(2,3)*F(z,10**10)/delta + F(1,2**80)
assert F(1,1)/(lo-1)<3 and 2*3**m>=100

diags, offs = [], []
operr = F(0)
for j in range(m):
    s = 3**j
    blo, _ = bracket_power(F(j+1),hi,K)
    _, bhi = bracket_power(F(j+1),lo,K)
    coef = (blo+bhi)//2
    # Each nonwrap shift is on one diagonal. Flooring its powers of 2
    # costs <= 1/K in operator norm in addition to the coefficient error.
    operr += F(max(bhi-coef,coef-blo)+1,K)
    digitword = np.arange(d-s)//s
    w = np.zeros(d-s,dtype=np.int64)
    active = np.ones(d-s,dtype=bool)
    for ell in range(j,m):
        digit = digitword % 3
        mask = active & (digit != 2)
        w[mask] = ((-1)**j)*(1-2*digit[mask])*(coef >> (3**ell-s))
        active &= digit == 2
        digitword //= 3
    assert not active.any()
    diags.append(w)
    offs.append(-s)

Lint = sparse.diags(diags,offs,shape=(d,d),format="csr",dtype=np.int64)
L = Lint.astype(float)/K
LT = L.T.tocsr()
one = np.ones(d)
G = LinearOperator((d,d),matvec=lambda x: LT@(L@x)+float(hupper)*x,dtype=float)
x,info = cg(G,LT@one,rtol=1e-9,atol=0,maxiter=3000)
assert info == 0
v = np.rint(J*x).astype(np.int64)
# All subsequent verification is integral/rational, including overflow checks.
assert m*K*int(np.max(np.abs(v)))+J*K < 2**63-1
r = J*K - Lint@v
def sqnorm_int(w,scale):
    return F(sum(int(t)**2 for t in w),d*scale**2)
xn = sqrt_up(sqnorm_int(v,J))
rn = sqrt_up(sqnorm_int(r,J*K))
# The wrap matrix has norm <= m * 2^(3^(m-1)-3^m) < 1/K.
assert m*K < 2**(3**m-3**(m-1))
full_sq_upper = (rn+operr*xn)**2 + ((F(1,K)+sqrt_up(hupper))*xn)**2
print("alpha bracket",lo,hi)
print("trial norm upper",xn,"nonwrap residual upper",rn,"matrix error",operr)
print("full residual upper",sqrt_up(full_sq_upper))
assert full_sq_upper < F(2,5)**2
print("Certified: dist(1, A C_11) < 2/5; any normalized kernel witness has norm > 5/2.")
```
