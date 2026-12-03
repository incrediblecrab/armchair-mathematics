```python
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import gcd

N = 131072

# Newton step for x^5 = 2: x' = x(12 - x^5)/10 doubles 3-adic precision.
x, e = 2, 1
while e < 5*N:
    e = min(2*e, 5*N)
    m = 3**e
    t = x * (12 - pow(x, 5, m)) % m
    x = (t + m * ((-t * pow(m % 10, -1, 10)) % 10)) // 10
assert 0 < x < m and pow(x, 5, m) == 2

# Split once; each base-243 digit accounts for one denominator exponent.
@cache
def radix_power(h):
    return 243**h

digits = bytearray(N)
def unpack(v, pos, size):
    if size <= 32:
        for i in range(pos, pos + size):
            v, digits[i] = divmod(v, 243)
        assert v == 0
    else:
        h = size // 2
        high, low = divmod(v, radix_power(h))
        unpack(low, pos, h)
        unpack(high, pos+h, size-h)

unpack(x, 0, N)
def residue(n):
    return x % radix_power(n)

def exact(n):
    p, q = residue(n), 3**n
    k, rem = divmod(p**5 - 2, q**5)
    assert rem == 0
    P, M = 2*p*k*q, k*q**5
    R = Fraction(M*M, P**3)
    assert R == Fraction(q**12, 8*p**3*(p**5-2))
    return p, q, k, P, M, R, q**12 - 8*p**3*(p**5-2)

control = exact(2)
assert control[:3] == (23, 9, 109) and control[5] == Fraction(4782969, 10609624)
print("control (p,q,k,P,M,R,certificate):", control)

trits = [sum(v >= b for b in (1, 3, 9, 27, 81)) for v in range(243)]
length = parity = eligible = even = small_k = explicit_scores = 0
best = None
cutoff = 0
max_gap = (-1, 0)
bands = {}
wins = []

for n, v in enumerate(digits, 1):
    if v:
        length = 5*(n-1) + trits[v]
    parity ^= v & 1
    if n < 8:
        continue
    gap = 5*n - length
    if gap > max_gap[0]:
        max_gap = (gap, n)
    if not parity:
        even += 1
        continue
    if length-1 < n+1 and residue(n)**5 - 2 < 2*radix_power(n):
        small_k += 1
        continue

    # For odd p, gcd(p,k) divides gcd(p,2)=1. A fifth-power k=h^5
    # is impossible: distinct positive fifth powers cannot differ by 2.
    eligible += 1
    E = 8*(length-1) - 12*n
    band = next(b for b in (31, 127, 1023, 8191, N) if n <= b)
    if band not in bands or E < bands[band][0]:
        bands[band] = (E, n)

    # p >= 3^(length-1) and 8(p^5-2)>p^5 imply R < 3^(-E).
    # Skip only if this proves both R<1 and R<=the incumbent.
    if best is not None and E >= cutoff:
        continue
    p, q, k, P, M, R, cert = exact(n)
    explicit_scores += 1
    assert k >= 2 and gcd(p, k*q) == 1
    if cert > 0:
        wins.append(n)
    if best is None or R > best[0]:
        best = (R, n, p, q, k, P, M, cert)
        cutoff = 0
        while 3**cutoff * R.numerator < R.denominator:
            cutoff += 1

assert even + small_k + eligible == N-7
print("N, root digit SHA256 (little-endian base 243):", N, sha256(digits).hexdigest())
print("tested, even, k<2 among odd, eligible:", N-7, even, small_k, eligible)
print("max leading zero trits (gap,n), all residues:", max_gap)
print("minimum E by band, upper endpoint -> (E,n), eligible:", bands)
print("explicit scores after rigorous pruning:", explicit_scores)
print("best (R,n,p,q,k,P,M,certificate):", best)
print("winning exponents:", wins)
```
