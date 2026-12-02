```python
import numpy as np
from sympy import cyclotomic_poly, isprime, n_order, primerange, symbols

N = 10**6
primes = list(primerange(2, N + 1))
x = symbols("x")

def sieve(z, ell):
    # Initially f[k] = z^k - 1; h stores prefix products for batch inversion.
    f = [1] * (N + 1)
    h = [1] * (N + 1)
    power = prod = 1
    for k in range(1, N + 1):
        power = power * z % ell
        f[k] = power - 1
        prod = prod * f[k] % ell
        h[k] = prod
    t = pow(prod, -1, ell)
    for k in range(N, 0, -1):
        h[k] = t * h[k - 1] % ell
        t = t * f[k] % ell

    # Apply each prime's Möbius operator f[k] <- f[k]/f[k/p].
    # Descending order preserves both source values until used.
    for p in primes:
        for j in range(N // p, 0, -1):
            k = j * p
            f[k] = f[k] * h[j] % ell
            h[k] = h[k] * f[j] % ell
    del h
    for k in (2, 3, 4, 6, 12, 30, 72, 105, 210, 385, 512):
        assert f[k] == int(cyclotomic_poly(k, x, polys=True).eval(z)) % ell
    return np.array(f[2:], dtype=np.int64)

for A, b in ((1, -1), (1, 0), (2, 0)):
    for u in range(40000, 50000, 2):
        ell = u**4 + A*u**3 + b*u*u - A*u + 1
        if not isprime(ell):
            continue
        orders = [int(n_order(z % ell, ell)) for z in (u, -u)]
        if min(orders) > N:
            break
    else:
        raise RuntimeError("No suitable prime and roots")
    for a, z, order in zip((A, -A), (u, -u), orders):
        assert (z**4 + a*z**3 + b*z*z - a*z + 1) % ell == 0
        assert ell < 2**63 and order > N
        vals = sieve(z, ell)
        perm = np.argsort(vals)
        sv = vals[perm]
        targets = ell - vals
        lo = np.searchsorted(sv, targets)
        hi = np.searchsorted(sv, targets, side="right")
        hits = [(int(i + 2), int(j + 2))
                for i in np.flatnonzero(hi > lo)
                for j in perm[lo[i]:hi[i]] if i <= j]
        print("a,b,ell,z,order =", (a, b, ell, z, order),
              "modular candidate pairs =", hits, flush=True)
        del vals, perm, sv, targets, lo, hi
```
