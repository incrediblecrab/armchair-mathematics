```python
import ctypes.util
import importlib.util
import math
import shutil
import time
import numpy as np
from sympy import nextprime

start = time.monotonic()
print("arithmetic backends:", {s: bool(importlib.util.find_spec(s)) for s in ("flint", "gmpy2", "numba")},
      {s: ctypes.util.find_library(s) for s in ("flint", "gmp")}, "c++:", shutil.which("c++"), flush=True)

ms = (23, 24, 25)
centers = {m*m: [2*m-d for d in range(math.isqrt(9*m), 0, -1) if m <= d*d] for m in ms}
wanted = {n: set(k+i for k in ks for i in (-1, 0, 1)) for n, ks in centers.items()}
N = max(wanted)
J = max(map(max, wanted.values()))
fac = [math.factorial(i) for i in range(N+1)]
keys = [(n, j, a) for n, js in wanted.items() for j in js for a in (0, 1)]
counts = dict.fromkeys(keys, 0)
M, p, num_primes = 1, 2**25, 0
ix = np.arange(N+1, dtype=np.int64)
one = np.array([1], dtype=np.int64)

def mul(x, y, length, p):
    return np.convolve(x[:length], y[:length])[:length] % p

def reciprocal(f, length, p):
    g = one
    while len(g) < length:
        t = min(2*len(g), length)
        e = -mul(f, g, t, p)
        e[0] += 2
        g = mul(g, e, t, p)
    return g

# If the last a transposed columns have height one, their shifted
# coordinates are 1,...,a. The remaining j-a coordinates, shifted by
# a+1, have weights z^y / (y!^2 (y+a+1)^2) and squared Vandermonde.
# F is their Hankel determinant divided by its lowest monomial,
# including its coefficient. The required count is (n!/j!)^2 [z^(n-j)]F.
while M <= fac[N]:
    p = int(nextprime(p))
    assert (N+1)*p*p < 2**63
    inv = [0, 1]
    for i in range(2, N+2):
        inv.append(-(p//i)*inv[p%i] % p)
    ifac = [1]
    for i in range(1, N+1):
        ifac.append(ifac[-1]*inv[i] % p)
    crt_inv = pow(M, -1, p)
    for a in (0, 1):
        j = a+1
        f = np.array([(ifac[y]*inv[y+a+1]*(a+1) % p)**2 % p
                      for y in range(N-j+1)], dtype=np.int64)
        prev_inv = one
        while True:
            if j == 2:
                assert int(f[4-j])*(fac[4]*ifac[j] % p)**2 % p == (13 if a == 0 else 9)
            for n, js in wanted.items():
                if j in js:
                    key = (n, j, a)
                    r = int(f[n-j])*(fac[n]*ifac[j] % p)**2 % p
                    counts[key] += M*((r-counts[key])*crt_inv % p)
            if j == J:
                break
            L = len(f)
            theta = ix[:L]*f % p
            h = (mul(f, ix[:L]*theta % p, L, p) - mul(theta, theta, L, p))[1:] % p
            nxt = mul(h, prev_inv, L-1, p) * (((j+1)*inv[j] % p)**2 % p) % p
            assert nxt[0] == 1
            prev_inv = reciprocal(f, L-2, p) if j+1 < J else one
            j, f = j+1, nxt
    M *= p
    num_primes += 1

S = 10**24
print("exact CRT:", num_primes, "primes;", M.bit_length(), "bits;", "N! bits:", fac[N].bit_length())
for n, ks in centers.items():
    stats = []
    for k in ks:
        l, c, r = (counts[n, k+i, 0] for i in (-1, 0, 1))
        allowed = counts[n, k+1, 1]
        tie = r-allowed
        gap = c*c-l*r
        capped = c*c-l*allowed
        loss = l*tie
        assert 0 < tie < r <= fac[n] and capped-gap == loss
        if gap <= 0:
            print("nonpositive actual gap:", n, k, *(hex(x) for x in (l, c, r, gap)))
        stats.append((k, S*gap//(c*c), S*loss//(c*c), S*loss//capped if capped > 0 else None))
    print("n =", n, "; (k, floor(10^24 D/P_k^2), floor(10^24 loss/P_k^2), floor(10^24 loss/capped_gap))")
    print(stats)
print("seconds:", round(time.monotonic()-start, 2))
```
