```python
from math import prod
from sympy import Poly, QQ, ZZ, factorint, isprime, legendre, primerange, symbols
from sympy.polys.galoistools import gf_add, gf_gcd, gf_monic, gf_mul, gf_pow_mod, gf_quo

x, y = symbols("x y")
T = 24
rows = {}
disc_class = {}
for r in range(2, T + 1):
    coeffs = Poly(legendre(r, x), x).all_coeffs()[::2]
    q = Poly.from_list(coeffs, y, domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
    assert q.degree() == r // 2
    rows[r] = [int(a) for a in q.all_coeffs()]
    delta = int(q.discriminant())
    fs = factorint(delta)
    assert delta > 0 and all(ell <= 2*r - 1 for ell in fs)
    disc_class[r] = prod(int(ell) for ell, e in fs.items() if e % 2)
    if r in (6, 7):
        print("r, primitive Q coefficients (descending), discriminant, squareclass:",
              r, rows[r], delta, disc_class[r])

def forced_character(a):
    return prod(-1 if ell == 2 or ell % 4 == 3 else 1 for ell in factorint(a))

print("Rows with forced nonsquare discriminant (r, squareclass):",
      [(r, s) for r, s in disc_class.items() if forced_character(s) == -1])

def prefix(p, t):
    n = (p - 1) // 2
    union = [1]
    counts = []
    for r in range(2, t + 1):
        assert pow(2*r - 1, n, p) == (1 if r % 2 else p - 1)
        assert pow(disc_class[r], n, p) == forced_character(disc_class[r]) % p
        f = gf_monic([a % p for a in rows[r]], p, ZZ)[1]
        # gcd(Q_r, Y^n+1), computing the large power only modulo Q_r.
        rem = gf_add(gf_pow_mod([1, 0], n, f, p, ZZ), [1], p, ZZ)
        g = gf_gcd(f, rem, p, ZZ)
        z = len(g) - 1
        if forced_character(disc_class[r]) == -1:
            assert z <= r // 2 - 2
        counts.append(z)
        overlap = gf_gcd(union, g, p, ZZ)
        union = gf_mul(union, gf_quo(g, overlap, p, ZZ), p, ZZ)
    return counts, len(union) - 1

moduli = {t: prod(primerange(3, 2*t)) for t in range(2, T+2)}
for t in range(2, T+1):
    if t < T and moduli[t] == moduli[t+1]:
        continue
    m = moduli[t]
    p = m * ((6*pow(m, -1, 8)) % 8) - 1
    sample = []
    while len(sample) < 8 and p < 2**64:
        if isprime(p):
            counts, covered = prefix(p, t)
            sample.append((p, counts, covered))
        p += 8*m
    if sample:
        p, counts, covered = sample[0]
        print("t =", t, "D_t =", t*t//4, "number of primes =", len(sample),
              "least p =", p, "z_2..z_t =", counts, "distinct hits =", covered,
              "distinct hits at each sampled (p, count) =", [(a, h) for a, _, h in sample],
              flush=True)
```
