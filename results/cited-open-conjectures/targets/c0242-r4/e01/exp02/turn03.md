```python
from math import isqrt
import numpy as np

# If both ratios hold, D_b > D_a and D_b > D_c. The first implies
# (2c+1)^2 > (2b+1)^2 + (2a+1)(2b+1) + (2a+1)^2 > 3(2a+1)^2.
# The second implies h < 2c^2: the sign of D_(r+1)-D_r is the
# sign of h+1-2(r+1)^2.
lo, C = 1201, 32768
width, witness_c, witness_a = min(
    (c-a, c, a) for c in range(lo, C+1)
    for a in [(isqrt(((2*c+1)**2-1)//3)-1)//2]
)
print("minimum denominator interval length, c, relaxed maximal a:",
      width, witness_c, witness_a, flush=True)

# D_b>D_a implies D_a>=D_0 by unimodality. Thus the simultaneous
# equations require u_c D_c / D_0 >= u_b-u_a >= 2.
# If h <= 2c, the last floor(c/2) factors in D_c / ((2c+1)D_0)
# are <= 2/3. Since (2/3)^2 < 1/2, this uniform bound excludes them.
assert C*(C+1)*(2*C+1) < 2*(1 << (lo//4))
print("h <= 2c excluded: uniform upper bound for u_c D_c / D_0 is",
      f"{C*(C+1)*(2*C+1)}/2^{lo//4} < 2", flush=True)

# Otherwise a prime p in [h+a+2, h+c+1] exceeds h and 2c+1.
# It divides the denominator of D_c/D_a but neither its numerator
# nor any factor of (u_b-u_a)/(u_c-u_b). Such a prime rules out a hit.
M = 2*C*C+C+1
end = M+1024
root = isqrt(end)
base = np.ones(root+1, dtype=np.bool_)
base[:2] = False
for p in range(2, isqrt(root)+1):
    if base[p]:
        base[p*p::p] = False
primes = [int(p) for p in np.flatnonzero(base) if p != 2]
prev, total, maxgap, endpoints = 2, 1, 0, None
for L in range(3, end+1, 2*(1 << 21)):
    U = min(end, L+2*(1 << 21)-2)
    if U % 2 == 0:
        U -= 1
    flags = np.ones((U-L)//2+1, dtype=np.bool_)
    for p in primes:
        if p*p > U:
            break
        first = max(p*p, L+(-L)%p)
        if first % 2 == 0:
            first += p
        flags[(first-L)//2::p] = False
    ix = np.flatnonzero(flags)
    if not len(ix):
        continue
    first, last = L+2*int(ix[0]), L+2*int(ix[-1])
    if first-prev > maxgap:
        maxgap, endpoints = first-prev, (prev,first)
    if len(ix) > 1:
        gaps = np.diff(ix)
        j = int(np.argmax(gaps))
        g = 2*int(gaps[j])
        if g > maxgap:
            maxgap, endpoints = g, (L+2*int(ix[j]),L+2*int(ix[j+1]))
    prev, total = last, total+len(ix)
print("sieve endpoint, prime count, last prime:", end, total, prev)
print("largest consecutive-prime gap and endpoints:", maxgap, endpoints)
assert prev >= M and maxgap <= width
print("all h, 1201 <= c <= 32768: zero simultaneous ratio equalities")
```
