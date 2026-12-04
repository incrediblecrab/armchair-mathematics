```python
from math import prod
import numpy as np
from sympy import Poly, Symbol, isprime, primerange

z = Symbol("z")

def crt_primes(k, count, bound):
    m = prod(primerange(3, 2*k + 1))
    a = next(1 + t*m for t in range(8) if (1 + t*m) % 8 == 3)
    found = []
    while len(found) < count:
        if a > bound:
            while not isprime(a):
                a += 8*m
            return found, a
        if a > 2*k and isprime(a):
            found.append(a)
        a += 8*m
    return found, None

def experiment(k, p):
    n = (p - 1)//2
    one = Poly(1, z, modulus=p)
    Z = Poly(z, z, modulus=p)
    a = b = covered = one
    I = 0
    row_counts = []

    for r in range(1, k):
        a, b = b, (2*r + 1)*(Z*b if r % 2 else b) - r*r*a
        d = b.degree()
        root_product = (-1)**d * int(b.TC()) * pow(int(b.LC()), -1, p) % p
        assert pow(root_product, n, p) == (-1)**d % p

        # gcd(B_{r+1}, Z^n+1), without expanding Z^n.
        h, x, e = one, Z.rem(b), n
        while e:
            if e & 1:
                h = (h*x).rem(b)
            x = (x*x).rem(b)
            e //= 2
        g = b.gcd(h + one)
        row_counts.append(g.degree())
        I += g.degree()
        covered = covered.lcm(g).monic()

    W = n - covered.degree()
    D = k*k//4

    # In split CRT coordinates U is represented by its live linear factors.
    # Updating live below is exactly U <- U/gcd(U,B_r).
    nonres = np.ones(p, dtype=bool)
    nonres[0] = False
    nonres[np.arange(1, n+1, dtype=np.int64)**2 % p] = False
    c = np.flatnonzero(nonres).astype(np.int64)
    assert c.size == n and p**3 + p**2 < 2**63

    def evaluate(f):
        v = np.zeros_like(c)
        for coeff in f.all_coeffs():
            v = (v*c + int(coeff)) % p
        return v

    live = evaluate(covered) != 0
    assert np.count_nonzero(live) == W
    u, v = evaluate(a), evaluate(b)
    I_full = I
    for r in range(k, n):
        w = (2*r + 1)*v
        if r % 2:
            w *= c
        u, v = v, (w - (r*r % p)*u) % p
        zeros = v == 0
        I_full += int(np.count_nonzero(zeros))
        live &= ~zeros

    W_full = int(np.count_nonzero(live))
    witness = product_Q = None
    if W_full:
        witness = int(c[live][0])
        assert pow(witness, n, p) == p-1
        u = v = product_Q = 1
        for r in range(1, n):
            u, v = v, ((2*r+1)*(witness if r % 2 else 1)*v - r*u) * pow(r+1, -1, p) % p
            product_Q = product_Q*v % p
        assert product_Q != 0

    print(k, p, n, row_counts, D, I, W, D-I, I-(n-W),
          I_full, W_full, witness, product_Q, flush=True)

print("k p n [gcd-degrees for rows 2..k] D_k I_k W_k slot_loss repeats I_n W_n least_survivor product_Q")
for k in range(2, 9):
    primes, next_untested = crt_primes(k, count=6, bound=50_000)
    for p in primes:
        experiment(k, p)
    if next_untested is not None:
        print("k", k, "next eligible prime beyond bound:", next_untested, flush=True)
```
