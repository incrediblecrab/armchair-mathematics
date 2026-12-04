```python
from math import comb, isqrt, lcm
import re

# Orient the support so B>=A. Put T=W+B-A, n=2A+T, and
# L=max_i min(s_i,T-s_i). An all-five-product hit must have T<4L:
# otherwise all five points lie in [0,L] or [T-L,T]. Reflect if needed
# so the left cluster has at least three. Between its two innermost
# points a<b the log derivative of prod_{s!=a,b}|x-s| is at least
# 1/L - 2/(T-2L) >= 0. Thus D_b>=D_a although C(n,A+b)>C(n,A+a).
#
# For an index i attaining L, the required equality becomes
# D_i*C(A+T,L) = D_0*C(A+L,L), with D_0/D_i <= T^3 (cancel s_i).
# The gcd of these binomials divides lcm(1,...,T): the disjoint
# length-L numerator blocks lie in [A+1,A+T]. For each p, its first
# power >T cannot occur in both blocks; in the block without that
# power, each lower power contributes at most one to v_p(binomial).
# Hence C(A+L,L) <= D_i*lcm(1,...,T) <= T^4*4^T.

Lmin = 51  # W>200 implies L>=51
assert (4*Lmin)**4 <= 2**Lmin and (Lmin+1)**4 < 2*Lmin**4
# Thus (1+A/L)^L <= C(A+L,L) <= 512^L, giving A<=511L.
# On the other hand C(A+T,L)/C(A+L,L) >= (1+L/(A+L))^L,
# since T>=2L. This ratio cannot exceed T^3 < (4L)^3.
cut = 32768
assert 513**512 > 2*512**512 and 2**(cut//512) > (4*cut)**3
assert 513*cut**3 > 512*(cut+1)**3
assert 3**Lmin > 2**Lmin*(4*Lmin)**3 and 3*Lmin**3 > 2*(Lmin+1)**3
# The first two comparisons rule out L>=cut; the last rules out A<L
# for L>=51. Now [A+T-L+1,A+T] is a block of L integers >T. It can
# contain no prime: such a prime would divide only the left-hand side
# of the required equality, because every prime factor of D_0 is <=T.

cap = cut-1
limit = 515*cap
prime = bytearray(b'\x01')*(limit+1)
prime[:2] = b'\x00\x00'
for p in range(2, isqrt(limit)+1):
    if prime[p]:
        prime[p*p::p] = bytes((limit-p*p)//p+1)

runs = re.compile(b'\x00+')
def max_prime_free(top):
    run = max(runs.finditer(prime, 0, top+1), key=lambda m: m.end()-m.start())
    return run.end()-run.start(), (run.start(), run.end()-1)

while cap >= Lmin:
    top = 515*cap
    length, witness = max_prime_free(top)
    print("L cap", cap, "A+T <=", top, "max prime-free length", length, witness)
    if length >= cap:
        break
    cap = length

if cap >= Lmin:
    # Replace the coarse 511L margin bound by the exact binomial bound.
    period = 1
    bounds = []
    for L in range(1, cap+1):
        for j in range(4*L-3, 4*L+1):
            period = lcm(period, j)
        if L < Lmin:
            continue
        rhs = (4*L)**4 * period
        lo, hi = 0, 511*L+1
        while hi-lo > 1:
            mid = (hi+lo)//2
            if comb(mid+L,L) <= rhs:
                lo = mid
            else:
                hi = mid
        assert comb(lo+L,L) <= rhs < comb(hi+L,L)
        bounds.append((lo+4*L, L, lo))
    top, attaining_L, max_A = max(bounds)
    length, witness = max_prime_free(top)
    print("exact envelope (A+T upper bound, L, margin bound)", (top, attaining_L, max_A))
    print("max prime-free length", length, witness)
    cap = min(cap, length)

print("unresolved L>=51:", list(range(Lmin, cap+1)))
```
