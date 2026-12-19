```python
from functools import cache
from fractions import Fraction
from math import gcd
from sympy import integer_nthroot, primerange

Q = 20_000
remaining = list(range(Q + 1))
factors = [[] for _ in range(Q + 1)]
for ell in map(int, primerange(2, 68)):
    for q in range(ell, Q + 1, ell):
        e = 0
        while remaining[q] % ell == 0:
            remaining[q] //= ell
            e += 1
        factors[q].append((ell, e))
qs = [q for q in range(2, Q + 1) if remaining[q] == 1]

@cache
def roots(ell, n, s, d):
    """All unit roots modulo ell**n, including singular lifts."""
    if n == 1:
        return tuple(x for x in range(1, ell) if pow(x, s, ell) == d % ell)
    h = ell ** (n - 1)
    m = h * ell
    return tuple(y for x in roots(ell, n - 1, s, d)
                 for y in range(x, m, h) if pow(y, s, m) == d % m)

controls = {
    (5, 109, 23, 9, 2): Fraction(4_782_969, 10_609_624),
    (4, 61_535, 63, 4, 1): Fraction((61_535 * 4**4)**2, (63 * 61_535 * 4)**3),
}
seen = set()
best = {}
hits = []
print("67-smooth denominators:", len(qs))
print("s | coprime (q,d) cells | roots with 0<p<q^3 | admissible | k>5000 | hits")
for s in range(4, 10):
    cells = small = admissible = high = hit_count = 0
    for q in qs:
        cap = q**3
        modulus = q**s
        plan = []
        h = 1
        for ell, e in sorted(factors[q], key=lambda z: z[0]**z[1], reverse=True):
            n = e * s
            m = ell**n
            plan.append((ell, n, m, h, pow(h, -1, m)))
            h *= m
        assert h == modulus
        for d in (*range(-8, 0), *range(1, 9)):
            if gcd(q, d) != 1:
                continue
            cells += 1
            local = [roots(ell, n, s, d) for ell, n, _, _, _ in plan]
            if not all(local):
                continue
            residues = [0]
            for (_, _, m, h, inv), rs in zip(plan, local):
                if h >= cap:
                    residues = [a for a in residues if a % m in rs]
                else:
                    # Each extension is >= a, so the cap is safe at every stage.
                    residues = [b for a in residues for r in rs
                                if (b := a + h * (((r - a) * inv) % m)) < cap]
                if not residues:
                    break
            small += len(residues)
            for p in residues:
                ps = p**s
                k, rem = divmod(ps - d, modulus)
                assert p > 0 and rem == 0
                if k < 2 or gcd(p, k*q) != 1 or integer_nthroot(k, s)[1]:
                    continue
                leg = ((2*p*q - 1)**s, k * (2*q*q)**s, (2*p*q + 1)**s)
                assert leg[0] < leg[1] < leg[2], (s, k, p, q, d, leg)
                admissible += 1
                high += k > 5000
                M = min(ps, k * modulus)
                P = abs(d) * p * k * q
                R = Fraction(M*M, P**3)
                obj = (s, k, p, q, d)
                if obj in controls:
                    assert R == controls[obj]
                    seen.add(obj)
                keys = [("all",), (s,)]
                if k > 5000:
                    keys += [("high",), (s, "high")]
                for key in keys:
                    if key not in best or R > best[key][0]:
                        best[key] = (R, obj, M, P)
                if R > 1:
                    hit_count += 1
                    hits.append((obj, M, P, M*M - P**3, leg))
    print(s, cells, small, admissible, high, hit_count, flush=True)
assert seen == set(controls)
print("Both regression controls recovered.")
for key, (R, obj, M, P) in best.items():
    print("best", key, "R =", R, "(s,k,p,q,d) =", obj, "M =", M, "P =", P)
print("Certified hits (object, M, P, margin, Legendre integers):", hits)
```
