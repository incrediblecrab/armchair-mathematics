```python
from array import array
from fractions import Fraction
from math import isqrt
from sympy import sieve

# Count r_3(2p) and r_f(2p) in the same integer sum: for r_f retain
# precisely the slices whose third coordinate is divisible by 5.
targets = [
    (7, 10004831, 5984), (11, 10017431, 3792),
    (19, 10904471, 3760), (23, 39520751, 7312),
    (31, 51634391, 5696), (43, 19578822071, 112672),
    (47, 547063237991, 711504), (59, 31157306843471, 4059920),
]

def sqrt_prime(a, q):
    if q % 4 == 3:
        s = pow(a, (q+1)//4, q)
        return s if s*s % q == a else None
    if q % 8 == 5:
        s = pow(a, (q+3)//8, q)
        v = s*s % q
        if v == a:
            return s
        return s*pow(2, (q-1)//4, q) % q if v == q-a else None
    if pow(a, (q-1)//2, q) != 1:
        return None
    d = q-1
    k = (d & -d).bit_length()-1
    d >>= k
    z = 2
    while pow(z, (q-1)//2, q) == 1:
        z += 1
    c, b, s = pow(z,d,q), pow(a,d,q), pow(a,(d+1)//2,q)
    while b != 1:
        j, v = 1, b*b % q
        while v != 1:
            j, v = j+1, v*v % q
        assert j < k
        u = pow(c, 1 << (k-j-1), q)
        c, k, s = u*u % q, j, s*u % q
        b = b*c % q
    return s

def counts(p):
    t = 2*p
    N = isqrt(t)+1
    rem = array('q', ((t-s*s) >> int(s%2==0) for s in range(N)))
    mult = array('I',[1])*N
    for q in sieve.primerange(3,N):
        a = t % q
        assert a != 0
        r = sqrt_prime(a,q)
        if r is None:
            continue
        assert r*r % q == a
        inert = q % 4 == 3
        for start in (r,q-r):
            for s in range(start,N,q):
                v = rem[s]
                if v < 0:
                    continue
                assert v % q == 0
                e, v = 1, v//q
                while v % q == 0:
                    e, v = e+1, v//q
                if inert and e%2:
                    rem[s] = -q
                else:
                    rem[s] = v
                    if not inert:
                        mult[s] *= e+1
    r3 = rf = 0
    for s,v in enumerate(rem):
        if v < 0:
            continue
        # The remaining cofactor is 1 or a prime > floor(sqrt(t)).
        if v % 4 == 3:
            rem[s] = -v
            continue
        assert v % 4 == 1
        contrib = 4*(1+(s!=0))*mult[s]*(1+(v!=1))
        r3 += contrib
        if s%5 == 0:
            rf += contrib
    return r3, rf

for Y,p,prior_rf in targets:
    r3,rf = counts(p)
    assert rf == prior_rf and r3%12 == 0 and (r3-rf)%4 == 0
    h, rg = r3//12, (r3-rf)//4
    b = Fraction(rf-rg,4)
    R = -4*b/(3*h)
    assert 5*rf == 12*h+16*b and R == 1-Fraction(5*rf,r3)
    print("SCORE", dict(Y=Y, p=p, rf=rf, r3=r3, h=h, b=str(b), R=str(R)), flush=True)
```
