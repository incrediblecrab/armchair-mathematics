```python
from fractions import Fraction
from math import gcd, isqrt
import numpy as np
from sympy import isprime, primerange

# Bound S_B itself, not just the clean subset, uniformly even as B grows.
# Truncate 1 - [q|m] + [q^2|m] - ... at odd J for a lower bound,
# even J for an upper bound. Both indicators take only the values 0 and 1.
# The truncated local density divided by the exact (q-1)/(q+1) is
# 1 + (-1)^J * 2/((q-1)*q^J). Each nonconstant term has two root classes.
def exponent(q, parity, h):
    J = 1 if parity else 2
    while q**(J-1) < 4*h:
        J += 2
    return J

def uniform_cutoff(h):
    delta = Fraction(3,4)
    D, EL, EU, k = 1, 3, 3, 0
    for q in map(int, primerange(3,10001)):
        if q % 4 != 3:
            continue
        k += 1
        D *= q
        delta *= Fraction(q-1,q+1)
        L,U = exponent(q,1,h),exponent(q,0,h)
        EL *= 1+2*L
        EU *= 1+2*U
        # The sum of the relative local truncation errors is at most
        # sum_{n>=3} 1/(2h*(n-1)*n) = 1/(4h).
        # Thus lower/true >= 1-1/(4h), upper/true <= 1/(1-1/(4h)).
        # CRT class-count errors are at most EL and EU respectively.
        # Since D | t-1, N = W+1 > sqrt(D)/5. Require E/(delta*N) <= 1/(2h).
        E = max(EL,EU)
        if delta**2 * D < (10*h*E)**2:
            continue
        # Future exponents never increase, and sqrt(q)*(q-1)/(q+1)
        # increases. Hence both discrepancy bounds hold permanently.
        if q*(q-1)**2 <= (1+2*max(L,U))**2*(q+1)**2:
            continue
        lower = 1-Fraction(1,4*h)-Fraction(1,2*h)
        upper = 1/(1-Fraction(1,4*h))+Fraction(1,2*h)
        assert 1-Fraction(1,h) < lower <= upper < 1+Fraction(1,h)
        print("relative tolerance 1/"+str(h), "certified for every B >=", q,
              "and every admissible prime; k =", k,
              "exact relative enclosure =", (str(lower),str(upper)), flush=True)
        return
    raise AssertionError("cutoff not reached")

for h in (10,100,1000,10000):
    uniform_cutoff(h)

def exact_survivors(B,p):
    qs = [int(q) for q in primerange(3,B+1) if q % 4 == 3]
    assert p < 2**64 and isprime(p) and p % 840 == 431
    t = 2*p
    N = isqrt(t)//5+1
    powers = []
    delta = Fraction(3,4)
    for q in qs:
        assert t % q == 1
        delta *= Fraction(q-1,q+1)
        r, mod, levels = pow(5,-1,q), q, []
        while mod <= t:
            assert 0 < r < mod and (25*r*r-t) % mod == 0
            levels.append((mod,r,mod-r))
            step = ((t-25*r*r)//mod * pow(50*r,-1,q)) % q
            r += mod*step
            mod *= q
        powers.append(levels)
    clean = survived = 0
    for lo in range(0,N,2**20):
        end = min(lo+2**20,N)
        exact = np.ones(end-lo,dtype=bool)
        exact[(-lo)%4::4] = False
        coprime = exact.copy()
        for levels in powers:
            local = np.ones(end-lo,dtype=bool)
            for j,(mod,r,s) in enumerate(levels,1):
                for root in (r,s):
                    pos = (root-lo)%mod
                    if pos < end-lo:
                        local[pos::mod] = (j%2 == 0)
                        if j == 1:
                            coprime[pos::mod] = False
            exact &= local
        assert not np.any(coprime & ~exact)
        clean += int(coprime.sum())
        survived += int(exact.sum())
    print("B,p,N,clean,S =", (B,p,N,clean,survived),
          "relative S/(delta*N) =", str(Fraction(survived,N)/delta), flush=True)
    return survived

assert exact_survivors(47,547063237991) == 34686
p = 3762571300073471
exact_survivors(67,p)
```
