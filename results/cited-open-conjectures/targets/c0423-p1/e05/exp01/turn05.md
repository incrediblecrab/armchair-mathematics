```python
from fractions import Fraction as F
from math import gcd, isqrt
import numpy as np
from sympy import primerange

# Certify a uniform lower bound even when B grows with p:
# at least half the predicted number of survivors have NO selected prime divisor.
# A(N) counts 0 <= w < N, 4 not dividing w, gcd(25*w*w-1,D)=1.
# Since t=1 mod D, these w survive regardless of all higher prime-power lifts.

# clean/delta = product (1-2/(q*(q-1))). Beyond q=11 the remaining
# primes lie among 19+4j. Bound the sum of their losses by the first
# term of 2/(18+4j)^2 plus its integral from j=0 to infinity.
ratio_lb = F(2,3)*F(20,21)*F(54,55)*(1-F(2,18**2)-F(1,36))
assert ratio_lb > F(3,5)
print("Uniform lower bound for clean/delta:", ratio_lb)

def ceilfrac(x):
    return -(-x.numerator // x.denominator)

def untouched(lo, hi, qs):
    total = 0
    while lo < hi:
        end = min(lo + 2**20, hi)
        keep = np.ones(end-lo, dtype=bool)
        keep[(-lo)%4::4] = False
        for q in qs:
            root = pow(5,-1,q)
            keep[(root-lo)%q::q] = False
            keep[(-root-lo)%q::q] = False
        total += int(np.count_nonzero(keep))
        lo = end
    return total

D, a, d = 1, 431, 840
delta = clean = F(3,4)
qs = []
checked_bins = 0
weakest = None
for q in map(int, primerange(3,300)):
    if q % 4 != 3:
        continue
    qs.append(q)
    k = len(qs)
    D *= q
    delta *= F(q-1,q+1)
    clean *= F(q-2,q)
    if q == 3:
        continue
    if q >= 11:
        a += d*(((pow(2,-1,q)-a)*pow(d,-1,q)) % q)
        d *= q
    assert gcd(a,d) == 1 and (2*a-1) % D == 0
    assert clean/delta >= ratio_lb

    # Inclusion-exclusion: for a subset of j primes there are 3*2^j
    # classes modulo 4 times their product. Each class-count error is <1.
    # Thus |A(N)-clean*N| <= 3^(k+1) for every integer N.
    err = 3**(k+1)
    # D | t-1 implies N=W+1 > sqrt(D)/5. This test, once true,
    # stays true: sqrt(q')*(q'-1)/(3*(q'+1)) > 1 for every q' >= 19.
    if q >= 19 and delta**2 * D >= (50*err)**2:
        assert 19*(19-1)**2 > 9*(19+1)**2
        print("Permanent analytic bound begins at B =",q,"k =",k,
              "D =",D,"delta =",delta,"class-count error <=",err,flush=True)
        break

    pmin = 10_000_002 + (a-10_000_002) % d  # prime not required
    Nmin = isqrt(2*pmin)//5 + 1
    T = ceilfrac(err/(clean-delta/2))
    # For N >= T, clean*N - err >= delta*N/2 already.
    # For each remaining [l,r], count A(l) exactly; A(N)/N >= A(l)/r.
    l, prev, count, bins = Nmin, 0, 0, 0
    while l < T:
        r = min(T-1, 17*l//16)
        count += untouched(prev,l,qs)
        assert 2*count*delta.denominator >= delta.numerator*r, (q,l,r,count)
        cert = (F(count,1)/(delta*r),q,l,r,count)
        if weakest is None or cert < weakest:
            weakest = cert
        prev,l = l,r+1
        bins += 1
    checked_bins += bins
    print("B",q,"least feasible N >=",Nmin,"analytic bound for N >=",T,
          "intervals requiring exact counts",bins,flush=True)
else:
    raise AssertionError("permanent threshold not reached")

print("Finite intervals verified:",checked_bins,
      "weakest (certified fraction of prediction,B,l,r,A(l)):",weakest)
print("Certified for EVERY admissible (B,p): S_B >= A(W+1) >= (W+1)*delta_B/2")
```
