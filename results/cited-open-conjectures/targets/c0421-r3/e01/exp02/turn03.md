```python
from fractions import Fraction
from math import prod
import numpy as np
from sympy import Poly, Symbol, isprime, primerange

z = Symbol("z")

# Quantify degree loss that remains compulsory in the prescribed CRT class:
# a nonsquare discriminant prevents a squarefree row from splitting completely.
one = Poly(1, z, domain="ZZ")
Z = Poly(z, z, domain="ZZ")
a = b = one
forced = []
for r in range(1, 64):
    a, b = b, (2*r + 1)*(Z*b if r & 1 else b) - r*r*a
    if b.degree() < 2:
        continue
    f = b.primitive()[1]
    disc = int(f.discriminant())
    assert disc > 0
    rem, kernel = disc, 1
    for ell in map(int, primerange(2, 2*(r+1) + 1)):
        odd = False
        while rem % ell == 0:
            rem //= ell
            odd = not odd
        if odd:
            kernel *= ell
    assert rem == 1
    oddpart = kernel if kernel & 1 else kernel//2
    chi = (-1 if kernel % 2 == 0 else 1) * (-1 if oddpart % 4 == 3 else 1)
    if chi == -1:
        forced.append(r+1)
    if r+1 <= 8:
        print("row, primitive polynomial, discriminant square class, CRT character:",
              r+1, f.as_expr(), kernel, chi)
for k in (6, 8, 16, 32, 64):
    bad = [r for r in forced if r <= k]
    print("k, rows forced nonsplit, lower bound on D_k-I_k:", k, bad, 2*len(bad))

# Exhaust the k=5 class up to 50000, including any prefixes with BOTH losses zero.
# Carry the same surviving factors through row n for every prime in the census.
def run(p):
    k, n = 5, (p-1)//2
    one = Poly(1, z, modulus=p)
    Z = Poly(z, z, modulus=p)
    a = b = covered = one
    degrees = []
    for r in range(1, k):
        a, b = b, (2*r+1)*(Z*b if r & 1 else b) - r*r*a
        d = int(b.degree())
        rp = (-1)**d * int(b.TC()) * pow(int(b.LC()), -1, p) % p
        assert pow(rp, n, p) == (-1)**d % p
        h, x, e = one, Z.rem(b), n
        while e:
            if e & 1:
                h = (h*x).rem(b)
            x = (x*x).rem(b)
            e >>= 1
        g = b.gcd(h + one)
        degrees.append(int(g.degree()))
        covered = covered.lcm(g)
    I = sum(degrees)
    W = n - int(covered.degree())

    nr = np.ones(p, dtype=bool)
    nr[0] = False
    nr[np.arange(1, n+1, dtype=np.int64)**2 % p] = False
    c = np.flatnonzero(nr).astype(np.int64)
    assert c.size == n and 2*p*p < 2**63

    def ev(f):
        v = np.zeros_like(c)
        for t in f.all_coeffs():
            v = (v*c + int(t)) % p
        return v

    live = ev(covered) != 0
    assert np.count_nonzero(live) == W
    u, v = ev(a.monic()), ev(b.monic())
    I_full = I
    for r in range(k, n):
        h = -r*r*pow((2*r-1)*(2*r+1), -1, p) % p
        u, v = v, ((c*v if r & 1 else v) + h*u) % p
        hit = v == 0
        I_full += int(np.count_nonzero(hit))
        live &= ~hit
    W_full = int(np.count_nonzero(live))
    witness = product_Q = None
    if W_full:
        witness = int(c[live][0])
        assert pow(witness, n, p) == p-1
        u = v = product_Q = 1
        for r in range(1, n):
            u, v = v, ((2*r+1)*(witness if r & 1 else 1)*v-r*u)*pow(r+1,-1,p) % p
            product_Q = product_Q*v % p
        assert product_Q
    print(p, degrees, I, W, 6-I, I-(n-W), I_full, W_full, witness, product_Q, flush=True)
    return 6-I, I-(n-W), Fraction(W_full, n), p

m = prod(map(int, primerange(3, 11)))
start = next(1+t*m for t in range(8) if (1+t*m) % 8 == 3)
print("p gcd_degrees I_5 W_5 slot_loss repeats I_n W_n least_c product_Q", flush=True)
rows = [run(p) for p in range(start, 50001, 8*m) if isprime(p)]
for loss, repeats in sorted({s[:2] for s in rows}):
    group = [(s[2], s[3]) for s in rows if s[:2] == (loss, repeats)]
    print("loss, repeats, count, min/max (survivor fraction, prime):",
          loss, repeats, len(group), min(group), max(group))
```
