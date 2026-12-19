```python
from fractions import Fraction
from math import factorial, isqrt
import numpy as np
from sympy import integer_nthroot

# Try to close the unbounded-radius tail, not just another dimension window.
# Write t=c-a. The first ratio implies t > (1-1/sqrt(3))*c > 21c/50.
assert 3*29**2 > 50**2

# At a hit, 2 <= u_c D_c/D_0 <= u_c(2c+1) exp(-u_c/(h+c+1)).
# For c >= 2^15, put x=c^(1/3)>=32. If h<=c^(5/3), then
# u_c/(h+c+1) >= x^3/(x^2+1) > x-1/x > log(2)+9log(x).
# The last difference is increasing (derivative 1+1/x^2-9/x).
# Since u_c(2c+1)<4c^3, this would contradict the lower bound.
z = Fraction(347, 500)
assert sum(z**i/factorial(i) for i in range(7)) > 2
assert 32-Fraction(1,32) > 46*z  # log(2)+9log(32)=46log(2)
print("necessary for c >= 32768: h > c^(5/3), t > 21c/50", flush=True)

# Let P be the product of [h+a+2,h+c+1], length t. Every prime of P
# must be <=2c+1: a larger prime cannot occur in [h-c+1,h-a]
# (all cross-differences are <=2c) or in the radius prefactors.
# For each prime dividing P, mark a term of maximal valuation. The
# unmarked product divides (t-1)!: for each prime power, at most
# floor((t-1)/p^j) of its multiples remain. Thus, writing s=pi(2c+1),
# h^(t-s) <= (t-1)!. We now check the opposite inequality in blocks.
start, stop = 1 << 15, 1 << 27
blocks = []
L = start
while L < stop:
    U = min(stop-1, L + L//128 - 1)
    blocks.append((L,U))
    L = U+1

ends = [2*U+1 for L,U in blocks]
M = ends[-1]
base = np.ones(isqrt(M)+1, dtype=np.bool_)
base[:2] = False
for p in range(2, isqrt(len(base)-1)+1):
    if base[p]:
        base[p*p::p] = False
primes = [int(p) for p in np.flatnonzero(base) if p != 2]
pi, j, prev = [], 0, 1
for low in range(3,M+1,2*(1<<20)):
    high = min(M,low+2*(1<<20)-2)
    flags = np.ones((high-low)//2+1, dtype=np.bool_)
    for p in primes:
        if p*p > high:
            break
        v = max(p*p,low+(-low)%p)
        if v%2 == 0:
            v += p
        flags[(v-low)//2::p] = False
    ix = np.flatnonzero(flags)
    while j < len(ends) and ends[j] <= high:
        pi.append(prev+int(ix.searchsorted((ends[j]-low)//2,side="right")))
        j += 1
    prev += len(ix)
assert len(pi) == len(blocks)

worst = None
fail = []
for (L,U),s in zip(blocks,pi):
    T = 21*L//50
    H = int(integer_nthroot(L**5,3)[0])
    # H^(T-s) > (T/2)^T >= (T-1)! by AM-GM. The inequality
    # h^(t-s) > (t-1)! then propagates from T to t because h>c.
    # Bit lengths give outward-rounded, exact bounds in units of 1/64 bit.
    lb = (H**64).bit_length()-1
    ub = (((T+1)//2)**64).bit_length()
    margin = (T-s)*lb - T*ub
    if T <= s or margin <= 0:
        fail.append((L,U,T,s,margin))
    entry = (Fraction(margin,64*T),L,U,T,H,s,margin)
    if worst is None or entry < worst:
        worst = entry
print("radius blocks, endpoints, pi(last endpoint):", len(blocks),
      (start,stop-1),pi[-1],flush=True)
print("failed blocks:",len(fail),fail[:3])
print("least certified bit margin per T, L,U,T,H,pi(2U+1),64x margin:",
      *worst,flush=True)

# For c >= 2^27, let N=h+c+1. Unimodality gives h<2c^2, so N<=(3c/2)^2.
# For each prime, v_p(P/(t-1)!) <= floor(log_p N). Charge the first
# two powers to primorials at 2c+1 and sqrt(N), respectively; all
# higher powers together cost at most N^floor(cuberoot(N)).
# primorial(m)<=4^m by induction using binom(2j+1,j)<=2^(2j).
# Consequently P/(t-1)! <= 2^(7c+2) * N^(2c^(2/3)).
# For 2^k <= c < 2^(k+1), log2 of the last factor divided by c
# is <=(4k+8)/2^(k/3) <= 1/4 starting at k=27 and decreasing.
k = 27
assert (4*(4*k+8))**3 <= 2**k
assert (k+3)**3 < 2*(k+2)**3
# Conversely P/(t-1)! >= (h/c)^t > c^(2t/3).
lower = Fraction(2,3)*k*Fraction(21,50)
upper = Fraction(29,4)+Fraction(2,2**k)
assert lower > upper
print("c >= 2^27: incompatible lower and upper log2(P/(t-1)!)/c bounds:",
      lower,upper)
if not fail:
    print("Combined with prior runs: no double equality at ANY radius for n=2h>8192.")
```
