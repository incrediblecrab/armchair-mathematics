```python
from math import gcd
from fractions import Fraction

H = 10**30
K = 10**6
B, Q = 100000, 10000
assert B**6 == H == K*Q**6
powers = [p**6 for p in range(B + 1)]
perfect = set(powers)

# Turn 1's maximum at s=6, q>=2, k<K. Screen against this rather than 1.
baseline = Fraction(704**2, 1650**3)
bn, bz = baseline.numerator, baseline.denominator
assert baseline == Fraction(512, 4640625)

# R <= q^9/(D^3*p^3*k). If D >= q^6/2, R <= 8/(q^9*p^3*k).
assert 8*bz < 2**9 * K * bn

def icbrt(n):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2)//3)
    while True:
        y = (2*x + n//(x*x))//3
        if y >= x:
            return x
        x = y

def scan():
    pairs = divisions = small_defects = eligible = improvements = hits = 0
    best, obj = baseline, (3, 2, 11, 25, 704, 1650)
    for q in range(2, Q + 1):
        V = powers[q]
        # For p<10q the gap to K*V is at least (10q)^5 > V/2.
        # At p=10q the fraction is not reduced.
        assert 2*(10*q)**5 > V
        lo = 10*q + 1
        pairs += B - lo + 1
        T = icbrt((bz*q**9 - 1)//(bn*K*lo**3))
        if T == 0:
            continue
        divisions += B - lo + 1
        far = V - T
        for p in range(lo, B + 1):
            A = powers[p]
            k, r = divmod(A, V)
            if r == 0 or T < r < far:
                continue
            if 2*r > V:
                k += 1
                d = r - V
            else:
                d = r
            small_defects += 1
            U = A - d
            if U > H or k < K or k in perfect or gcd(p,q) != 1 or gcd(p,k) != 1:
                continue
            eligible += 1
            M, P = min(A,U), abs(d)*p*k*q
            n, z = M*M, P**3
            if n*bz <= bn*z:
                continue
            # The mediants with the two Farey parents bound precisely the
            # interval of irrational numbers having p/q as a convergent.
            t = pow(p, -1, q)
            h = (p*t - 1)//q
            L = (p+h)**6 - k*(q+t)**6
            R = (2*p-h)**6 - k*(2*q-t)**6
            if not (L < 0 < R):
                assert n <= z
                continue
            improvements += 1
            if n > z:
                hits += 1
                print("HIT (s,p,q,k,d,M,P,M^2,P^3,h,t,L,R)",
                      (6,p,q,k,d,M,P,n,z,h,t,L,R), flush=True)
            if n*best.denominator > best.numerator*z:
                best, obj = Fraction(n,z), (p,q,k,d,M,P)
    print("s=6 k>=10^6: pairs above 10q", pairs, "divmods", divisions,
          "nonzero defects surviving bound", small_defects, "eligible survivors", eligible,
          "convergents beating baseline", improvements, "hits", hits)
    print("combined s=6 maximum for q>=2:", best, "(p,q,k,d,M,P)", obj)

scan()
```
