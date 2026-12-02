```python
from math import isqrt
import numpy as np
from sympy import isprime

# Check the local Newton polygon data for every row of the large example.
ell = 8191
s = (ell - 1) // 2
assert isprime(ell)
fac = np.ones(ell, dtype=np.int64)
invfac = fac.copy()
for i in range(1, ell):
    fac[i] = fac[i-1] * i % ell
invfac[-1] = pow(int(fac[-1]), -1, ell)
for i in range(ell-1, 0, -1):
    invfac[i-1] = invfac[i] * i % ell

def local_row(r):
    # Coefficient of X^(r-2j) is (-1)^j (2r-2j)! /
    # (2^r j! (r-j)! (r-2j)!). Every denominator is an ell-adic unit.
    j = np.arange(r//2 + 1, dtype=np.int64)
    t = 2*r - 2*j
    val = t // ell
    a = fac[t % ell] * invfac[j] % ell
    a = a * invfac[r-j] % ell
    a = a * invfac[r-2*j] % ell
    a = a * pow((ell+1)//2, r, ell) % ell
    a[1::2] = -a[1::2] % ell
    a[val != 0] = 0
    return val, a

H = 0
for k in range(1, s+1):
    v, a = local_row(s+k)
    w, b = local_row(s-k)
    assert np.all(w == 0) and np.all(v[:k] == 1) and np.all(v[k:] == 0)
    assert np.array_equal(a[k:], b)
    # On a 2k-cycle, the odd part L of lcm(1,...,s) is a half-turn
    # precisely when k is odd.
    H += k if k % 2 else 0
assert H == ((s+1)//2)**2
print("ell, Newton polygons checked, conditional distinct prefix hits:", ell, s, H)

# Bound EVERY qualifying p, without searching through p. From the
# quadratic subfields, chi(q)=+1 for primes q<2ell-1 except chi(ell)=-1
# (including q=2 when ell>=5). Hence ell is the least nonresidue.
# For t=ceil(p/ell), t*ell-p is in [1,ell-1], so chi(t)=-1 and
# p>ell*(ell-1). We work only below that bound, hence below p and ell^2.
#
# For x=1,...,N and y=0,...,N-1 let S=sum chi(x+y).
# Completing the x-sum of squares gives p*N-N^2, since two distinct
# translates of chi have correlation -1. Thus S^2 <= N^2*(p-N).
# Lower-bound S exactly using the forced signs at smooth integers.
def obstruction(ell):
    assert ell >= 5 and isprime(ell)
    basic = ell*(ell-1) + 1
    maxN = min(6_000_000, (basic-1)//2)
    cap = 2*maxN
    unknown_start = 2*ell-1
    prime = np.ones(cap+1, dtype=bool)
    prime[:2] = False
    for q in range(2, isqrt(cap)+1):
        if prime[q]:
            prime[q*q::q] = False
    large = np.flatnonzero(prime[unknown_start:]) + unknown_start

    # +1 only when certified; use -1 for both known negatives and unknowns.
    lo = np.ones(cap+1, dtype=np.int8)
    lo[ell::ell] = -1
    for j in range(1, cap//unknown_start+1):
        end = large.searchsorted(cap//j, side="right")
        lo[j*large[:end]] = -1

    grid = sorted({max(1, maxN*i//256) for i in range(1,257)})
    count, moment, prev = 0, 0, 0
    sums = {}
    for z in sorted(set(grid) | {2*n for n in grid}):
        a = lo[prev+1:z+1]
        count += int(a.sum(dtype=np.int64))
        moment += int(a @ np.arange(prev+1,z+1,dtype=np.int64))
        sums[z] = (count,moment)
        prev = z

    best = None
    for n in grid:
        c1,b1 = sums[n]
        c2,b2 = sums[2*n]
        # The multiplicity of x+y=z is min(z,2N-z).
        lower_S = 2*b1-b2 + 2*n*(c2-c1)
        if lower_S > 0:
            lower_p = n + (lower_S**2+n*n-1)//(n*n)
            if best is None or lower_p > best[0]:
                best = (lower_p,n,lower_S)
    lower_p,n,lower_S = best
    lower_p = max(basic,lower_p)
    h = ((ell+1)//4)**2
    print(dict(ell=ell, N=n, S_lower=lower_S, p_at_least=lower_p,
               forced_hits=h, prefix_survivors_at_least=lower_p//2-h),
          flush=True)

for ell in (5,7,11,31,127,509,1021,4093,8191):
    obstruction(ell)
```
