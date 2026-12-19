```python
from math import comb, factorial
from hashlib import sha256
from collections import Counter
import numpy as np
from sympy import prevprime

def reduce_mod(a, p):
    return (a.astype(np.int64) % p).astype(np.float64)

def inverse_series(f, length, p):
    g = np.ones(1)
    while len(g) < length:
        m = len(g)
        v = min(m, length - m)
        err = reduce_mod(np.convolve(f[:m+v], g)[m:m+v], p)
        high = reduce_mod(-np.convolve(g[:v], err)[:v], p)
        g = np.concatenate((g, high))
    return g

def cdf_residues(n, K, p):
    # F_k(x) = D_k(sqrt(x)). Radial Toda gives
    # F_{k+1} F_{k-1} = F_k (x F_k')' - x (F_k')^2.
    top = n + K - 1
    assert top < p and (top + 1)*(p - 1)**2 < 2**53
    # np.convolve is direct convolution. Each product and each partial sum
    # of reduced nonnegative coefficients is an exactly representable integer.
    j = np.arange(top + 1, dtype=np.float64)
    f = np.empty(top + 1)
    invfac = pow(factorial(top) % p, -1, p)
    for i in range(top, -1, -1):
        f[i] = invfac * invfac % p
        invfac = invfac * i % p
    scale = pow(factorial(n) % p, 2, p)
    out = [0, int(f[n]) * scale % p]
    prev = np.ones(1)
    for k in range(1, K):
        length = len(f) - 1
        i = j[1:length+1]
        d = reduce_mod(i * f[1:], p)
        num = np.convolve(f[:length], reduce_mod(i*d, p))[:length].copy()
        num[1:] -= np.convolve(d, d)[:length-1]
        nxt = reduce_mod(num, p)
        if k > 1:
            inv = inverse_series(prev, length, p)
            nxt = reduce_mod(np.convolve(nxt, inv)[:length], p)
        prev, f = f, nxt
        assert f[0] == 1
        out.append(int(f[n]) * scale % p)
    return out

assert np.diff(cdf_residues(8, 8, 2097143)).tolist() == [
    1, 1429, 14337, 17557, 6105, 841, 49, 1
] if prevprime(2**21) == 2097143 else True

m = 3
n = m**6
left, right = 2*m**3 - 8*m, 2*m**3 + 8*m
halo = 10
lo, K = left - halo, right + halo
total = factorial(n)
cat = comb(2*n, n) // (n+1)
U = [0] * (K+1)
modulus, p, primes_used = 1, 2**21, 0
while modulus <= total:
    p = int(prevprime(p))
    if primes_used == 0:
        assert np.diff(cdf_residues(8, 8, p)).tolist() == [
            1, 1429, 14337, 17557, 6105, 841, 49, 1
        ]
    v = cdf_residues(n, K, p)
    assert v[1] == 1 and v[2] == cat % p
    inv = pow(modulus % p, -1, p)
    U = [a + modulus * (((b-a) * inv) % p) for a, b in zip(U, v)]
    modulus *= p
    primes_used += 1

assert all(0 <= a < b <= total for a, b in zip(U, U[1:]))
assert U[1] == 1 and U[2] == cat
seed = [U[k] - U[k-1] for k in range(lo, K+1)]
print("n, target, extracted, CRT primes, CRT bits, n! bits:",
      n, (left, right), (lo, K), primes_used, modulus.bit_length(), total.bit_length())
print("SHA256 of comma-separated decimal masses, increasing k:",
      sha256(",".join(map(str, seed)).encode("ascii")).hexdigest())

a, origin = seed, lo
first_strong = {}
for depth in range(halo):
    b, ratios, strong = [], [], []
    for i in range(1, len(a)-1):
        k = origin + i
        x, y = a[i]**2, a[i-1]*a[i+1]
        b.append(x-y)
        if x < y:
            radius = depth + 1
            base = seed[k-radius-lo:k+radius-lo+1]
            print("NEGATIVE: n, k, depth, bit length of magnitude:",
                  n, k, radius, (y-x).bit_length())
            print("Exact straight-line certificate: start at k =", k-radius,
                  "with the following integers; apply shrinking L", radius, "times:")
            print(base)
            raise SystemExit
        if left <= k <= right:
            if y:
                ratios.append((10**6*x // y, k))
            if 8*x >= 21*y:
                ok = True
            elif 2*x <= 5*y:
                ok = False
            else:
                ok = x*x - 3*x*y + y*y >= 0
            if ok:
                first_strong.setdefault(k, depth)
                strong.append(k)
    min_floor = min(t for t, k in ratios)
    print("depth, tested target sites, floor(10^6 min R), minimizing bin sites, sites R>=r:",
          depth, right-left+1, min_floor, [k for t,k in ratios if t == min_floor], len(strong))
    if len(strong) == right-left+1:
        print("All target sites meet the persistent threshold at depth", depth)
        print("First threshold depth histogram:", sorted(Counter(first_strong.values()).items()))
        break
    a, origin = b, origin+1
```
