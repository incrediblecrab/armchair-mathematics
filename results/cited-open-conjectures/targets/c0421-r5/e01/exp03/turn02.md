```python
from math import comb, prod
import numpy as np
from sympy import Poly, ZZ, primerange, symbols
from sympy.polys.galoistools import gf_add, gf_sub, gf_gcd, gf_pow_mod

x = symbols("x")
F = {r: [(-1)**k * comb(r, k) * comb(2*r-2*k, r)
         for k in range(r//2 + 1)] for r in range(2, 11)}  # 2^r Q_r
P = {r: Poly.from_list(f, x, domain=ZZ) for r, f in F.items()}
bad = {ell: prod(abs(int(P[r].discriminant() *
                         prod(P[r].resultant(P[s]) for s in range(2, r))))
                 for r in range(2, ell)) for ell in (5, 7, 11)}
assert all(bad.values())

def row_matches(r, h, p):
    f = [a % p for a in F[r]]
    d, j, m = r//2, max(0, r-h), (p-1)//2
    if d == 1:
        c = -f[1] * pow(f[0], -1, p) % p
        return pow(c, m, p) == (p-1 if j else 1)
    t = gf_pow_mod([1, 0], m, f, p, ZZ)
    if len(gf_gcd(f, gf_sub(t, [1], p, ZZ), p, ZZ))-1 != d-j:
        return False
    if j:
        D = j & -j
        if D > 1:
            t = gf_pow_mod([1, 0], (p**D-1)//2, f, p, ZZ)
        if len(gf_gcd(f, gf_add(t, [1], p, ZZ), p, ZZ))-1 != j:
            return False
    return True

def signature(ell, p):
    # Test the stronger predicted obstruction: among primes <= 2ell-3,
    # ell alone is a nonresidue. In particular ell is the least nonresidue.
    return all(pow(q, (p-1)//2, p) == (p-1 if q == ell else 1)
               for q in primerange(2, 2*ell-2))

def full_product(c, p):
    a = z = fac = num = den = 1
    for r in range(1, (p-1)//2):
        a, z = z, ((2*r+1)*(c if r & 1 else 1)*z - r*r*a) % p
        if not z:
            return 0
        fac = fac*(r+1) % p
        num, den = num*z % p, den*fac % p
    return num*pow(den, -1, p) % p

for ell in (5, 7):
    matches = signature_checks = ell_survives = 0
    witnesses = []
    for p in primerange(2*ell+1, 30001):
        if bad[ell] % p == 0:
            continue
        if not all(row_matches(r, ell//2, p) for r in range(2, ell)):
            continue
        matches += 1
        assert signature(ell, p)
        assert p > ell*(ell-1)
        signature_checks += 1
        for c in range(ell, p):
            if pow(c, (p-1)//2, p) != p-1:
                continue
            v = full_product(c, p)
            if v:
                ell_survives += c == ell
                if len(witnesses) < 3:
                    witnesses.append((p, c, v))
                break
        else:
            print("COUNTEREXAMPLE:", p, flush=True)
            raise SystemExit
    print("ell, bound, good signed profiles, stronger signatures verified,"
          " least nonresidue survives full range, sample (p,c,product):",
          ell, 30000, matches, signature_checks, ell_survives, witnesses, flush=True)

for p in (239, 12671, 12841):
    m = (p-1)//2
    square = np.zeros(p, dtype=bool)
    y = np.arange(m+1, dtype=np.int64)
    square[y*y % p] = True
    c = np.flatnonzero(~square).astype(np.int64)
    a = np.ones(m, dtype=np.int64)
    z = a.copy()
    count = np.zeros(m, dtype=np.int64)
    for r in range(1, m):
        L = ((2*r+1)*c % p) if r & 1 else 2*r+1
        a, z = z, (L*z - (r*r % p)*a) % p
        count += z == 0
    I, H = int(count.sum()), int(np.count_nonzero(count))
    print("ell=7 full range: p, I_m, E_m, S_m, histogram by hit multiplicity:",
          p, I, I-H, m-H, np.bincount(count).tolist(), flush=True)

ell = 11
stages = [0]*10  # stage 1: character sieve; stage r: signed rows 2 through r
deepest, example = 0, None
for p in primerange(2*ell+1, 5000001):
    if not signature(ell, p) or bad[ell] % p == 0:
        continue
    stages[0] += 1
    last = 1
    for r in range(2, ell):
        if not row_matches(r, ell//2, p):
            break
        stages[r-1] += 1
        last = r
    if last > deepest:
        deepest, example = last, p
print("ell=11 through 5000000: counts after signature, then rows 2..10:",
      stages, "first prime attaining deepest row:", (deepest, example), flush=True)
```
