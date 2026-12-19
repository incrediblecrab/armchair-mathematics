```python
from math import gcd, isqrt
import numpy as np
from sympy import integer_nthroot, primerange

# Finish the small-linear-block search with no cap on q or k.
# Let a=min(u,v), b=max(u,v), p=B*b^4+s, s=+/-1, h=(p^2+1)/w^4.
# Turn 8 gives p*(B*h)^9 < 2*a^36 for a hit, and h >= H if a<=4095.
# Since B*b^4 <= p+1 <= 3*p/2, this implies B^10*b^4 < 3*a^36/H^9.
A, H, Z = 4095, 64_000_001, 10**9
PLOW = 10000000069999999985000  # inclusive exclusion from turn 7
H9 = H**9
assert 2*A**36 > PLOW

# Exact cofactor sieve for p^2+1 = h*w^4. After removing the wheel
# primes, the residual h must be n times a unit fourth power modulo L.
wheelmods = (16, 5, 13, 17, 29, 37, 41)
res, L = [0], 1
for m in wheelmods:
    fourths = {pow(t, 4, m) for t in range(1, m) if gcd(t, m) == 1}
    inv = pow(L, -1, m)
    res = [r + L*(((t-r)*inv) % m) for r in res for t in fourths]
    L *= m
res = np.array(res, dtype=np.int64)
assert L**2 < 2**63 and len(res) == len(set(res.tolist()))
trial = [2] + [int(t) for t in primerange(5, 1000) if t % 4 == 1]
assert all(t in trial for t in wheelmods[1:])

def possible_w(n, hcap):
    w0, h0 = 1, 1
    for t in trial:
        if n % t == 0:
            e = 0
            while n % t == 0:
                e += 1
                n //= t
            if t == 2:
                h0 *= 2**e
            else:
                h0 *= t**(e % 4)
                w0 *= t**(e // 4)
            if h0 > hcap:
                return None
    cap = min(n, hcap//h0)
    assert gcd(n, L) == 1
    starts = ((n % L)*res) % L
    for first in starts[starts <= min(cap, L)].tolist():
        for h1 in range(first, cap+1, L):
            if n % h1 == 0:
                m = n//h1
                r = isqrt(isqrt(m))
                if r**4 == m:
                    return w0*r
    return None

stats = [0]*5
bands = [0]*4
maxcap = (0,)
hits = []
for a in range(3, A+1, 2):
    # a=1 is impossible already from p*(B*h)^9 < 2.
    lo = max(a+2, Z//a+1)
    C = 3*a**36//H9
    Bmax = int(integer_nthroot(C//lo**4, 10)[0])
    if not Bmax:
        continue
    a2, a4 = a*a, a**4
    hi = [0] + [isqrt(isqrt(C//B**10)) for B in range(1, Bmax+1)]
    for r in range(1, a):
        if gcd(r, a) != 1:
            continue
        r4 = r**4
        invr4 = pow(r4, -1, a)
        for s in (-1, 1):
            # B*b^4 = D mod a^4, D=-2s. Enumerate b mod a and B
            # first, then uniquely lift b twice by Newton-Hensel.
            D = -2*s
            B0 = (D*invr4) % a
            if B0 > Bmax:
                continue
            inv4D = pow(4*D, -1, a2)
            der1 = (r*inv4D) % a
            for B in range(B0, Bmax+1, a):
                stats[0] += 1
                t = r + a*((-((B*r4-D)//a)*der1) % a)
                c = t + a2*((-((B*t**4-D)//a2)*t*inv4D) % a2)
                if c < lo:
                    c += ((lo-c+a4-1)//a4)*a4
                if c % 2 == 0:
                    c += a4
                for b in range(c, hi[B]+1, 2*a4):
                    stats[1] += 1
                    p = B*b**4+s
                    u, v = (b, a) if s == 1 else (a, b)
                    assert (p-1) % u**4 == (p+1) % v**4 == 0
                    if p <= PLOW or p*(B*H)**9 >= 2*a**36:
                        continue
                    stats[2] += 1
                    n, z = p*p+1, a*b
                    # R>1 iff h^9*p^12*(p^2-1)^4 < z^36*(p^2+1)^5.
                    den = p**12*(n-2)**4
                    hcap = int(integer_nthroot((z**36*n**5-1)//den, 9)[0])
                    if hcap < H:
                        continue
                    stats[3] += 1
                    bands[min((a-1)//1024, 3)] += 1
                    maxcap = max(maxcap, (hcap, p, a, b, B, s))
                    w = possible_w(n, hcap)
                    if w is None:
                        continue
                    q = z*w
                    U = p**4-1
                    k, rem = divmod(U, q**4)
                    P = p*k*q
                    assert not rem and k >= 2 and isqrt(k)**2 != k
                    assert gcd(p, k*q) == 1 and gcd(z, w) == 1
                    assert U**2 > P**3 and q**9 > p**3*U
                    assert (2*p*q-1)**4 < (2*q*q)**4*k  # Legendre
                    stats[4] += 1
                    hits.append((p, q, k, u, v, w, U**2, P**3))

print("a cap:", A, "counts [Hensel lifts, odd b in range, p filters, exact hcap>=H, hits]:", stats)
print("exact cofactor tests by a band of width 1024:", bands)
print("largest (hcap,p,a,b,B,s):", maxcap)
print("certificates (p,q,k,u,v,w,M^2,P^3):", hits)
if not hits:
    print("Every remaining odd-q, d=+1 quartic hit must have min(u,v)>=4097,",
          "uv>10^9, w>400000000, q>400000000000000000, p>", PLOW)
```
