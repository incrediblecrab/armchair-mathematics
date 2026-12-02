```python
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from hashlib import sha256
from time import monotonic
import numpy as np

# Strengthened necessary condition: BOTH [m-b+1,m] and [m+b+1,m+d]
# are 2d-smooth (all prime factors <=2d). In the first interval a
# prime p>2d kills the b,c,d numerators after clearing D_d, but not D_d.
# The two equations would then require 2E_a=1 and 2a^2 E_a=0 mod p.
# In the second interval the surviving columns are either just d or
# just c,d; their determinant is nonzero mod p since p>c+d.
# Hence a smooth interval of length k=max(b,d-b)>=d/2 ends at t>=m.

# An elementary prime-count upper bound: theta_2(x)=sum log2(p)<=2x
# by the central-binomial induction. Partial summation from y=256 gives
# pi(x) <= 2x/u + pi(y)-theta_2(y)/8 + integral_y^x 2/(ln(2)*log2(t)^2) dt,
# u=log2(x). This is <=2x/(u-2): the latter minus 2x/u dominates the
# initial constant at y, and its derivative dominates the integrand
# because 2(u-2)>=u/ln(2) for u>=8 (ln(2)>2/3).
cap = 1 << 25
odd = np.ones(cap//2, dtype=np.bool_)
odd[0] = False
for p in range(3, isqrt(cap)+1, 2):
    if odd[p//2]:
        odd[p*p//2::p] = False
ps = np.r_[2, 2*np.flatnonzero(odd)+1]
small = [int(p) for p in ps[ps<=256]]
theta_floor = prod(small).bit_length()-1
assert len(small)-Q(theta_floor,8) <= Q(2*256,6)-Q(2*256,8)

# Tighter exact counts for 2^i <= d < 2^(i+1), i=15,...,23:
# pi(2d)/d <= 7/(2(i+1)). Check pi(x)/x at the left endpoint
# and every upward jump, so no rounding of a logarithm is involved.
for i in range(15,24):
    u,v = 1 << (i+1), 1 << (i+2)
    a,b = np.searchsorted(ps, (u,v))
    assert 4*(i+1)*a <= 7*u
    assert np.all(4*(i+1)*np.arange(a+1,b+1,dtype=np.int64) <= 7*ps[a:b])
del ps, odd

# Certify all boxes 2^j <= m < 2^(j+1), under d<m/32.
# 8d^2>=m+1, b<4 sqrt(m), by the moment bounds in the preceding run.
# For the smooth interval, every prime power dividing binom(t,k)
# contributes p^v <= t <= 2m, by the factorial valuation formula.
# Conversely binom(t,k) >= (2(m-k+1)/(k+1))^k >= (3m/(2k))^k
# (k<=m/32 and k>=4). Its log lower bound increases with k here.
worst = None
nbox = 0
for j in range(34,256):
    for i in range((j-3)//2,j-4):
        ell = max(5, j-i-1)   # log2(m/d) >= ell
        q = 1-Q(2)**(2+(j+2)//2-i)  # (d-b)/d >= q
        lower = max((Q(ell)+Q(3,2))/2, q*(ell+Q(1,2)))
        # First lower bound uses k>=d/2, second uses k>=qd.
        # log2(3/2)>1/2. Bounds are for log2(binom(t,k))/d.
        pi_per_d = Q(7,2*(i+1)) if i<=23 else Q(4,i-1)
        upper = (j+2)*pi_per_d
        assert lower > upper, (j,i,lower,upper)
        row = (lower-upper,j,i)
        worst = row if worst is None else min(worst,row)
        nbox += 1
print("smooth-binomial contradictions:", nbox, "dyadic boxes;",
      "minimum exact log2 margin per d and its (j,i):", worst, flush=True)

# Supply d<m/32 without using an external prime-gap theorem. For each
# octave use cells of width W=2^j/128. As b<4 sqrt(m)<W, cells i+2 and
# i+3 beyond the cell i containing m each give a prime p>m+b and
# p<=m+4W<=m+m/32. If d>=4W, reduction of the original moment equations
# at each prime kills C and leaves only d or both c,d. The latter requires
# c+d=p (c,d<=m<p). Two different primes cannot both equal c+d.
#
# Deterministic prime certificate: p=1+u*2^e with 2^(2e)>p and
# 3^((p-1)/2)=-1 mod p. For every prime factor r of p, the order
# of 3 mod r is divisible by 2^e; thus r>sqrt(p) and p is prime.
wheel = prod(p for p in small if p>=5)
def certified_prime(x, W, e):
    step = 1 << e
    u0 = (x-1+step-1)//step
    u0 += (pow(step,-1,3)-u0) % 3
    for u in range(u0,(x+W-2)//step+1,3):
        p = 1+u*step
        if gcd(p,wheel)==1 and pow(3,(p-1)//2,p)==p-1:
            assert x <= p < x+W and p < step**2
            return p
    raise ArithmeticError(("cell without a certificate",x,W,e))

h = sha256()
count = 0
start = monotonic()
for j in range(34,256):
    x, W, e = 1<<j, 1<<(j-7), (j+3)//2
    assert 16*(2*x) < W*W
    for cell in range(131):
        p = certified_prime(x+cell*W,W,e)
        h.update((str(p)+"\n").encode())
        count += 1
    if (j+1)%32==0 or j==255:
        print("prime cover completed through m < 2^%d;"%(j+1),
              "prime certificates:",count,flush=True)
    if monotonic()-start > 235:
        break
print("new exclusion: 2^34 <= m < 2^%d;"%(j+1),
      "exact matches 0; prime-certificate SHA256:",h.hexdigest(),flush=True)
```
