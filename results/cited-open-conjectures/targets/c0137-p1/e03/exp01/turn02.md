```python
from itertools import combinations
import sympy as s
from sympy.polys.galoistools import gf_pow_mod, gf_gcd, gf_sub

y = s.symbols("y")
bases = [15, 21, 33, 35, 39, 51, 55, 57, 65]
P = {n: s.Poly(s.cyclotomic_poly(n, y), y, domain=s.ZZ) for n in bases}

def fiber(a, b):
    return P[a].mul_ground(P[b].eval(2)) + P[b].mul_ground(P[a].eval(2))

# Independent certificates for the exact X=2 fibers, without rational factorization.
pairs = [(a, b) for a, b in combinations(bases, 2) if P[a].degree() != P[b].degree()]
certified, unresolved, primes_used = 0, [], set()
for a, b in pairs:
    F = fiber(a, b)
    d = F.degree()
    possible = set(range(1, d // 2 + 1))
    witnesses = []
    for p in s.primerange(2, 102):
        h = F.set_modulus(p)
        if h.degree() != d:
            continue
        _, factors = h.factor_list()
        degrees = sorted(g.degree() for g, e in factors for _ in range(e))
        assert sum(degrees) == d
        sums = {0}
        for k in degrees:
            sums |= {i + k for i in sums}
        if possible - sums:
            witnesses.append((p, degrees))
            primes_used.add(p)
        possible &= sums
        if not possible:
            break
    if not possible:
        certified += 1
    else:
        unresolved.append((a, b, sorted(possible)))
    if (a, b) == (15, 35):
        print("seed subset-sum witnesses:", witnesses, flush=True)
print("fibers certified:", certified, "of", len(pairs),
      "primes used:", sorted(primes_used), "unresolved:", unresolved, flush=True)

# Seek a short, single-prime Rabin certificate for the seed.
F = fiber(15, 35)
d = F.degree()
print("Phi_15(2), Phi_35(2):", P[15].eval(2), P[35].eval(2), flush=True)
for p in s.primerange(2, 512):
    h = F.set_modulus(p)
    if h.degree() != d or not h.is_irreducible:
        continue
    f = [int(c) % p for c in h.monic().all_coeffs()]
    Y = [1, 0]
    def delta(j):
        return gf_sub(gf_pow_mod(Y, p**j, f, p, s.ZZ), Y, p, s.ZZ)
    checks = [(d // q, gf_gcd(f, delta(d // q), p, s.ZZ))
              for q in s.factorint(d)]
    assert not delta(d) and all(g == [1] for _, g in checks)
    print("seed prime:", p, "Frobenius identity at:", d,
          "proper-index gcds:", checks, flush=True)
    break
```
