```python
from array import array
from fractions import Fraction
from math import isqrt

targets = [(29, 20_019_022), (83, 684_067_514_062), (97, 2_241_736_254_382)]
Umax = isqrt(max(t for _, t in targets))
sieve = bytearray(b"\1") * (Umax + 1)
sieve[:2] = b"\0\0"
for d in range(2, isqrt(Umax) + 1):
    if sieve[d]:
        sieve[d*d::d] = bytes((Umax-d*d)//d + 1)
primes = [p for p in range(3, Umax + 1, 2) if sieve[p]]

def root(v, p):
    v %= p
    if not v:
        return 0
    if p % 4 == 3:
        r = pow(v, (p+1)//4, p)
        return r if r*r % p == v else None
    if pow(v, (p-1)//2, p) != 1:
        return None
    # Tonelli-Shanks; p is an odd prime and v is a nonzero square.
    d, k = p-1, 0
    while d % 2 == 0:
        d //= 2
        k += 1
    z = 2
    while pow(z, (p-1)//2, p) == 1:
        z += 1
    c, b, r = pow(z, d, p), pow(v, d, p), pow(v, (d+1)//2, p)
    while b != 1:
        i, x = 1, b*b % p
        while x != 1:
            i += 1
            x = x*x % p
        assert i < k
        g = pow(c, 1 << (k-i-1), p)
        c = g*g % p
        r, b, k = r*g % p, b*c % p, i
    assert r*r % p == v
    return r

def exact(t):
    U = isqrt(t)
    assert t % 4 == 2 and U*U < t
    # For even j the residual has exactly one factor of 2; for odd j it is odd.
    rem = array('Q', ((t-j*j) >> int(j % 2 == 0) for j in range(U+1)))
    ways = array('I', (int(v % 4 == 1) for v in rem))
    for p in primes:
        if p > U:
            break
        r = root(t, p)
        if r is None:
            continue
        for start in ((r, p-r) if r else (0,)):
            for j in range(start, U+1, p):
                if not ways[j]:
                    continue
                v, e = rem[j]//p, 1
                while v % p == 0:
                    v //= p
                    e += 1
                rem[j] = v
                if p % 4 == 1:
                    ways[j] *= e+1
                elif e % 2:
                    ways[j] = 0

    # A surviving cofactor >1 must be prime since (U+1)^2 > t.
    for j, v in enumerate(rem):
        if ways[j] and v != 1:
            assert v % 4 == 1
            ways[j] *= 2
    r3 = 4*(2*sum(ways)-ways[0])
    rf = 4*(2*sum(ways[::5])-ways[0])
    assert r3 % 12 == 0 and rf % 16 == 0
    h = r3//12
    b = Fraction(5*rf-r3, 16)
    R = -4*b/(3*h)
    assert R == 1-Fraction(5*rf, r3)
    if not rf:
        return h, rf, 0, b, R, None

    w = next(j//5 for j in range(0, U+1, 5) if ways[j])
    M = t-25*w*w
    for u in range(isqrt(M//2)+1):
        v = isqrt(M-u*u)
        if u*u+v*v == M:
            break
    else:
        raise AssertionError("positive two-square count without a witness")
    if u % 2 == 0:
        u, v = v, u
    u = u if u % 5 == 1 else -u
    v = v if v % 5 == 1 else -v
    x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
    assert 20*(x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2)+2 == t
    return h, rf, rf//16, b, R, (x, y, z)

assert exact(22)[:5] == (2, 0, 0, Fraction(-3, 2), 1)
for Y, t in targets:
    h, rf, orbits, b, R, xyz = exact(t)
    if Y == 29:
        assert (h, rf, R) == (1620, 3824, Fraction(4, 243))
    print("Y,t,n,h,rf,rf/16,b,R,P-witness:", Y, t, (t-2)//20,
          h, rf, orbits, str(b), str(R), xyz, flush=True)
```
