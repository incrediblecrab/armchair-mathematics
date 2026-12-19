```python
from fractions import Fraction as Q
from math import isqrt
from time import monotonic
import numpy as np

# B_s = binom(2m,m-s)/binom(2m,m). Write E_s for B_s with its
# sign in the proposed sum. The two equations are sum(E)=1/2,
# sum(s^2 E)=0. The product formula gives
# 1-B_s <= s^2/(m+1), B_s <= 2^(-s^2/(m+s)).
# Consequently 8d^2 >= m+1: the four signs sum to an integer,
# and replacing them by E_s must change that integer by at least 1/2.

# Uniformly for m >= 225, b < 4 sqrt(m). Indeed, take k=ceil(4 sqrt(m)).
# k <= 5 sqrt(m) <= m/3, hence B_k <= 2^-12. If b >= k, then
# 1/4 < B_a < 3/4 by the first equation, so a^2 B_a > m/16.
# But s^2 B_s decreases for s(s+1)>=m, so the second equation gives
# a^2 B_a <= 3 k^2 B_k <= 75m/4096.
assert Q(3, 4096) < Q(1, 4) and Q(75, 4096) < Q(1, 16)

# Two smooth intervals: every integer in [m-a+1,m] or [m+b+1,m+d]
# has all prime factors <= 2d. For the first interval a larger prime
# kills every numerator but not the common denominator D_d=prod(m+i).
# For the second it kills the denominator and all but one or two terms.
# Two surviving terms would require c^2=d^2 mod p, impossible for p>2d.

# Certify a whole infinite tail, m >= 2^256, using rational inequalities.
# Put L=log2(m). Clearing D_b gives |E_c+E_d| >= 1/(2D_b), since
# B_c>B_d. Likewise |E_d| >= 1/(2D_c). Since D_s <= (2m)^s,
# c^2 <= 2m(2+b(L+1)), d^2 <= 2m(1+c(L+1)). In succession:
# c <= 4 sqrt(L+1) m^(3/4), d <= 4 (L+1)^(3/4) m^(7/8).
E = 256
K = E.bit_length()  # log2(L+1)/L is decreasing, <= K/E
den1 = Q(E, 8) - 3 - Q(3*K, 4)
assert den1 > 0  # log2(m/(2d)) >= den1*L/E, so m-d > m/2

# theta_2(x)=sum_{p<=x} log2(p) <= 2x by induction: at x=2t use
# binom(2t,t) <= 2^(2t); at x=2t+1 use binom(2t+1,t) <= 2^(2t)
# for the primes > t+1. Split pi(2d) at 2d/1024. As d>2^126,
# primes above the split have log2(p)>117.
pi_ratio = Q(1, 512) + Q(4, 117)
assert pi_ratio < Q(1, 27)

# For either smooth interval of length k ending at t, binom(t,k)
# is >= (m/(2d))^k, and <= (2m)^pi(2d): the p-part of a binomial
# is <= t, by the factorial valuation formula. Bound h=max(a,d-b).
h1 = Q(E+1, 27) / den1
assert h1 < Q(1, 2)  # h/d <= h1; now d < 2b < 8 sqrt(m)
den2 = Q(E, 2) - 4
h2 = Q(E+1, 27) / den2
assert h2 < Q(1, 13)  # hence a/b < 1/12, d/b < 13/12

# Subtract b^2 times the first moment equation from the second:
# (B_a-1/2)b^2 <= a^2 + 2(d^2-b^2). Now a < b/12 < sqrt(m)/3.
lhs = Q(1, 2) - Q(1, 9)
rhs = Q(1, 144) + 2*(Q(13, 12)**2 - 1)
assert lhs > rhs
print("Infinite tail m >= 2^256 excluded.",
      "Successive bounds on h/d:", h1, h2,
      "final necessary inequality contradicted:", lhs, "<=", rhs, flush=True)

# Extend the contiguous finite range. In each block certify sufficiently
# short prime-free runs to infer d < H, then bound the two smooth runs
# using primes, repairing long prime-free runs with large-factor witnesses.
# If both runs have length <= h and m >= 800h^2, then b < 9h:
# (1/2-1/800)b^2 <= 3h^2+4bh, which fails at and above b=9h.
# Thus d<10h and sum(1-B_s) < 400h^2/(m+1) < 1/2, impossible.
assert (Q(1, 2)-Q(1, 800))*81 > 3+4*9

FIRST, END, WIDTH = 2**24, 2**36, 2**22
cap = isqrt(END + 8*(isqrt(END)+1))+2
base = np.ones(cap+1, dtype=np.bool_)
base[:2] = False
for p in range(2, isqrt(cap)+1):
    if base[p]:
        base[p*p::p] = False
primes = [int(x) for x in np.flatnonzero(base)]

def prime_gaps(x, y):
    xodd = x | 1
    seg = np.ones((y-xodd)//2+1, dtype=np.bool_)
    for p in primes[1:]:
        if p*p > y:
            break
        t = max(p*p, ((xodd+p-1)//p)*p)
        if not (t & 1):
            t += p
        seg[(t-xodd)//2::p] = False
    points = np.r_[x-1, xodd+2*np.flatnonzero(seg), y+1]
    return points, np.diff(points)-1

def has_large_factor(t, bound):
    v = t
    for p in primes:
        if p*p > v:
            break
        while v % p == 0:
            v //= p
    # Every factor removed is <= sqrt(t) <= bound. The residual is
    # either prime or one.
    return v > bound

start = monotonic()
largest = repairs = blocks = 0
for L in range(FIRST, END, WIDTH):
    R = min(END-1, L+WIDTH-1)
    H = 8*(isqrt(R)+1)
    x, y = L-H, R+H
    h = isqrt(L//800)
    assert x > 2*H and isqrt(y) < 2*H
    points, gaps = prime_gaps(x, y)
    g = int(gaps.max())
    assert g < H//4

    # For every m in the block, b < H/2. There are two primes in
    # (m+H/2,m+H], one in each interval of length H/4. If d>=H,
    # reduction of the original binomial equations at either prime p
    # leaves only d, or c and d. The latter requires c+d=p since
    # c,d<=m<p. Two distinct primes cannot both equal c+d. Thus d<H.
    for i in np.flatnonzero(gaps > h):
        run = 0
        for t in range(int(points[i])+1, int(points[i+1])):
            run = 0 if has_large_factor(t, 2*H) else run+1
            assert run <= h, (L, R, t, h)
        repairs += 1
    largest = max(largest, g)
    blocks += 1
    if ((R+1) & R) == 0:
        print("completed through m =", R, "largest prime-free run =", largest,
              "long gaps checked for composite witnesses =", repairs, flush=True)
    if monotonic()-start >= 215:
        break
print("contiguous extension:", FIRST, R, "inclusive;", blocks, "blocks;",
      "exact matches: 0; largest prime-free run:", largest,
      "repaired gaps:", repairs, flush=True)
```
