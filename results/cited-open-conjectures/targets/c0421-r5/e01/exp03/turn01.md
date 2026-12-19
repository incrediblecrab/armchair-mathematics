```python
from math import comb, lcm
from functools import cache
from sympy import primerange, ZZ
from sympy.polys.galoistools import (
    gf_strip, gf_diff, gf_gcd, gf_add, gf_sub, gf_pow_mod,
)

@cache
def coeffs(r):
    # Coefficients of 2^r Q_r, in descending order.
    return tuple((-1)**k * comb(r, k) * comb(2*r-2*k, r)
                 for k in range(r//2 + 1))

def reduced_P(r, ell):
    f = [0] * (r + 1)
    scale = pow(2, -r, ell)
    for k, a in enumerate(coeffs(r)):
        f[2*k] = a * scale % ell
    return gf_strip(f)

local_rows = 0
for ell in primerange(3, 128):
    h = (ell - 1)//2
    b = lcm(*range(1, h + 1, 2))
    hits = 0
    for r in range(ell):
        f = reduced_P(r, ell)
        assert len(gf_gcd(f, gf_diff(f, ell, ZZ), ell, ZZ)) == 1
        if r <= h:
            assert len(f) - 1 == r
        else:
            j = r - h
            assert f == reduced_P(h - j, ell)
            assert len(f) - 1 == r - 2*j
            assert coeffs(r)[0] % ell == 0 and coeffs(r)[0] % ell**2 != 0
            if b % (2*j) == j:
                hits += j
                assert j % 2 == 1
            else:
                assert j % 2 == 0
        local_rows += 1
    assert hits == ((h + 1)//2)**2
print("Local reduction, squarefreeness, valuation and packet checks:",
      local_rows, "rows; all odd primes ell <= 127", flush=True)

def gcd_degree(f, g, p):
    return len(gf_gcd(f, g, p, ZZ)) - 1

def matches(ell, p):
    # Verify the predicted signed Frobenius cycle type in EACH row,
    # not just the predicted total number of nonresidue hits.
    h, m = (ell - 1)//2, (p - 1)//2
    fs = []
    for r in range(2, ell):
        f = [a % p for a in coeffs(r)]
        j = max(0, r - h)
        pos = (r if not j else h - j)//2
        if len(f) == 2:
            c = -f[1] * pow(f[0], -1, p) % p
            if pow(c, m, p) != (1 if pos else p - 1):
                return False
        else:
            t = gf_pow_mod([1, 0], m, f, p, ZZ)
            if gcd_degree(f, gf_sub(t, [1], p, ZZ), p) != pos:
                return False
            if j:
                D = j & -j
                # A root with c^((p^D-1)/2)=-1 has degree exactly D:
                # D is a power of 2, so every proper subfield consists of squares.
                if D > 1:
                    t = gf_pow_mod([1, 0], (p**D - 1)//2, f, p, ZZ)
                if gcd_degree(f, gf_add(t, [1], p, ZZ), p) != j:
                    return False
        fs.append(f)
    return all(gcd_degree(f, g, p) == 0
               for i, f in enumerate(fs) for g in fs[:i])

def eval_scaled(r, c, p):
    v = 0
    for a in coeffs(r):
        v = (v*c + a) % p
    return v

def full_witness(p):
    m = (p - 1)//2
    first_hits = {}
    for c in range(2, p):
        if pow(c, m, p) != p - 1:
            continue
        a = z = fac = numerator = denominator = 1
        for r in range(1, m):
            a, z = z, ((2*r + 1)*(c if r % 2 else 1)*z - r*r*a) % p
            if not z:
                first_hits[c] = r + 1
                break
            fac = fac*(r + 1) % p
            numerator = numerator*z % p
            denominator = denominator*fac % p
        else:
            return c, numerator*pow(denominator, -1, p) % p
    assert len(first_hits) == m
    return "COUNTEREXAMPLE: c -> first vanishing row", first_hits

for ell in (3, 5, 7):
    n = 0
    for p in primerange(2*ell + 1, 250001):
        if not matches(ell, p):
            continue
        m = (p - 1)//2
        nonsquares = set(range(1, p)) - {x*x % p for x in range(1, m + 1)}
        rows = {r: sorted(c for c in nonsquares if eval_scaled(r, c, p) == 0)
                for r in range(2, ell)}
        rows = {r: cs for r, cs in rows.items() if cs}
        distinct = set().union(*map(set, rows.values()))
        I = sum(map(len, rows.values()))
        assert I == len(distinct) == ((ell + 1)//4)**2
        print("ell,p =", (ell, p), "prefix hits by row =", rows,
              "(I,E,S) =", (I, I-len(distinct), m-len(distinct)),
              "full (survivor, product Q_0..Q_m mod p) =", full_witness(p),
              flush=True)
        n += 1
        if n == 3:
            break
    print("Matching good primes reported:", n, "for ell =", ell, flush=True)
```
