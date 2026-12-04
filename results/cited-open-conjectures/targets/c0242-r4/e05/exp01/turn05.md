```python
from fractions import Fraction as F
from math import comb, isqrt

# An exact signature has a sub-signature with no proper sub-sum equal to
# the target. Order its offsets 1 <= r1 < ... < rs <= h, s <= 4.
# R_r = C(2h,h-r)/C(2h,h) = C(h,r)/C(h+r,r); target = 1/2.
# After i<s terms the nonzero residual has size >= 1/(2*prod D_j),
# D_j=C(h+r_j,r_j). It also has size <= 4 R_{r_{i+1}}.
#
# R_r <= exp(-r^2/(h+1/2)), by multiplying
# (1-x)/(1+x) <= exp(-2x) for x=(j-1/2)/(h+1/2).
# For h>=150000 this gives R_r <= 2^(-(4/3)*r^2/h):
# ln 2 < 7/10 since the first four terms of exp(7/10) already exceed 2.
x = F(7, 10)
assert 1 + x + x*x/2 + x**3/6 > 2

def barriers(H, bounds):
    assert F(4, 3) * F(7, 10) * (1 + F(1, 2*H)) < 1
    logden = F(0)
    certificate = []
    for u in bounds:
        # If r_i >= u*h, the two residual bounds contradict this inequality.
        slack = F(4, 3)*u*u - logden - F(3, H)
        assert slack > 0
        certificate.append((str(u), str(slack)))
        # For r_i < u*h, D_i <= [3(1+u)/u]^(u*h), since
        # C(h+r,r) <= [e(h+r)/r]^r and that bound increases with r.
        bits = 0
        while 2**bits < 3*(1+u)/u:
            bits += 1
        logden += bits*u
    return certificate

H0, H1 = 150_000, 2**36
print("Exact (offset fraction, positive exponent slack) certificates:")
print("h >=", H0, barriers(H0, [F(1,256), F(1,5), F(9,10)]))
print("h >=", H1, barriers(H1, [F(1,131072), F(1,80), F(3,10), F(1)]))

# Thus for h>=H1 no minimal signature can use j=0 (offset h).
# For H0<=h<H1 at most ONE offset can be >=9h/10. If it is h,
# find a prime 19h/10 < q <= 2h. The center and every other selected
# coefficient are divisible by q: their indices j satisfy 2h-q < j < q.
# But C(2h,0)=1, so a lone j=0 is impossible mod q.
# Certify a cover of this entire finite interval, not sampled rows.
limit = isqrt(2*H1)
sieve = bytearray(b'\x01')*(limit+1)
sieve[:2] = b'\x00\x00'
for p in range(2, isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p+1)
primes = [p for p in range(2,limit+1) if sieve[p]]

def isprime_exact(q):
    for p in primes:
        if p*p > q:
            return True
        if q % p == 0:
            return False
    assert q <= limit**2 or isqrt(q) <= limit
    return True

cover = []
a = H0
while a < H1:
    q = 2*a-1
    while not isprime_exact(q):
        q -= 2
    b = min(H1-1, (10*q-1)//19)
    assert a <= b and 19*b < 10*q and q <= 2*a
    cover.append((a,b,q))
    a = b+1
assert cover[-1][1] == H1-1
print("Certified prime intervals:", len(cover), "first:", cover[0],
      "last:", cover[-1], "integer h covered:", sum(b-a+1 for a,b,q in cover))

# For h=p^a, a>=1, (1+X)^(2h) == (1+X^h)^2 mod p, so all
# noncentral coefficients with 0<j<h are divisible by p. But the
# normalized target C(2h,h)/2=C(2h-1,h-1) is 1 mod p by Lucas,
# including p=2. Consequently EVERY signature, even after deleting
# any zero sub-sums, must contain j=0.
for p in (2,3,5,7,11,13,17,19):
    h = p
    while h <= 300:
        assert (comb(2*h,h)//2) % p == 1
        assert all(comb(2*h,j) % p == 0 for j in range(1,h))
        h *= p
print("Conclusion: no <=4-site signature for any prime power h >= 150000.")
print("Together with the finite census: all prime powers h=p^a >= 5 are excluded.")
```
