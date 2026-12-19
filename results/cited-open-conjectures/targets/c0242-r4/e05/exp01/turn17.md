```python
from fractions import Fraction as F
from math import comb, isqrt, prod
from collections import Counter
import numpy as np
from sympy import prevprime, isprime

# Independent, shorter bridge for the GLOBAL extension exclusion.
# It only needs the first-window census up to h=150000, not the
# prime-translate classifications or the 40-million-row sparse census.
lo, hi = 150_000, 40_000_001

# For h>=lo a singleton cannot give B_h(r)=1/2: then r<=sqrt(h)
# while its denominator is >=(h/(16r))^r>2. A zero subsum takes at
# least three distinct sites, so every <=4-site signature is minimal.
assert lo > 32**2
cost = F(0)
for u in (F(1,256), F(1,5), F(9,10)):
    assert F(4,3)*u*u > cost+F(3,lo)
    b = 0
    while 2**b < 3*(1+u)/u:
        b += 1
    cost += b*u

# At most one site has j<=h/10. q1 excludes any selected j<=2h-q1
# in the old row. Then q2 sees only the newly added endpoint in the
# enlarged row. This establishes eta=0 throughout the finite bridge.
a, blocks = lo, 0
while a <= hi:
    q2 = int(prevprime(2*a+1))
    q1 = int(prevprime(q2))
    b = min(hi, (10*q1-1)//19)
    assert a<=b and 19*b<10*q1 and q1<q2<=2*a and isprime(q1) and isprime(q2)
    a, blocks = b+1, blocks+1
print("Endpoint cancellation: two-prime covering blocks:", blocks, flush=True)

# Now H=h+1. Turn 15's exact two-equation argument gives a=r_2<sqrt(10H)
# and den(B_H(R)) <= 2H^2*C(H+a,a)*4^a. Certify the useful uniform
# bound R<H/3 already at H=150000, not just at 40 million.
u = F(isqrt(10*lo)+1, lo)
b = 0
while 2**b < 3*(1+u)/u:
    b += 1
cost = (b+2)*u + F(1+2*(lo-1).bit_length(),lo)
assert cost < F(1,9)
print("Uniform log2-denominator cost/H:", cost, "< 1/9; hence R<H/3.")

# Both (H-a,H] and (H+a,H+R] must be prime-free: all their primes
# would exceed 2R. Let l be the greatest prime <=H. Then a<=H-l,
# so the least prime q>2H-l also satisfies q>H+a. Thus R<=q-H-1.
# Compare this upper bound with H+1<=8R^2 using only integer arithmetic.
limit = hi+10_000
sieve = bytearray(b'\1')*(limit+1)
sieve[:2] = bytes(2)
for p in range(2,isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p+1)
P = np.flatnonzero(np.frombuffer(sieve,dtype=np.uint8))
unresolved = []
worst = (0,None)
for start in range(lo+1, hi+2, 200_000):
    H = np.arange(start,min(start+200_000,hi+2),dtype=np.int64)
    left = P[np.searchsorted(P,H,side="right")-1]
    ix = np.searchsorted(P,2*H-left,side="right")
    assert ix.max()<len(P)
    rr = P[ix]-H-1
    k = int(rr.argmax())
    if int(rr[k])>worst[0]:
        worst = (int(rr[k]),int(H[k]))
    unresolved.extend(map(int,H[8*rr*rr>=H+1]))
print("H tested:", hi-lo+1, "largest prime-based R upper bound and its H:",
      worst, "unresolved H:", len(unresolved), unresolved[:30], flush=True)

# Fallback for any short exceptional intervals: independently exclude
# the *original* signature modulo aligned primes by exact two-plus-two.
def modular_bridge(h):
    i = int(np.searchsorted(P,h,side="right"))
    ps = []
    for p0 in P[i-6:i][::-1]:
        p = int(p0)
        ps.append(p)
        T = h-p
        assert p>2*T and 3*T<h
        mod = prod(ps)
        v = [0]*(3*T+1)
        target = 0
        for q in ps:
            t = h-q
            E = mod//q * pow(mod//q,-1,q)
            for j in range(2*t+1):
                v[j] += E*comb(2*t,j)
            for r in range(1,t+1):
                v[2*T+r] += E*2*comb(2*t,t-r)
            target += E*comb(2*t,t)
        z = list({0} | {sign*x%mod for x in v for sign in (-1,1)})
        pairs = {(x+y)%mod for i,x in enumerate(z) for y in z[:i+1]}
        if not any((target-x)%mod in pairs for x in pairs):
            return len(ps)
    return 0

fallback = Counter(modular_bridge(H-1) for H in unresolved)
print("Fallback counts by number of primes:",dict(fallback))
print("Independent bridge complete:", not fallback[0])
```
