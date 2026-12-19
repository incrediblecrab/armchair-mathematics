```python
from collections import defaultdict, Counter
from functools import cache
from math import prod
from fractions import Fraction
import sympy as sp

x = sp.Symbol("x")
B, t = 3000, 257
primes = list(map(int, sp.primerange(2, B + 1)))
groups = defaultdict(list)

def enumerate_indices(n, D, start):
    if n > 1:
        groups[D].append(n)
    for i in range(start, len(primes)):
        p = primes[i]
        d, k = D * (p - 1), n * p
        if d >= B:
            break
        while d < B:
            enumerate_indices(k, d, i + 1)
            k *= p
            d *= p

enumerate_indices(1, 1, 0)
indices = sorted(n for ns in groups.values() for n in ns)
assert len(indices) == len(set(indices))
for D, ns in groups.items():
    ns.sort()
    assert all(sp.totient(n) == D for n in ns)
pairs = sum(len(ns) * (len(ns) - 1) // 2 for ns in groups.values())
doublings = sum(sum(n % 2 == 1 and 2*n in ns for n in ns) for ns in groups.values())
print("indices, max index, degrees, nonsingleton degrees, unordered distinct pairs, odd doublings:",
      len(indices), max(indices), len(groups), sum(len(ns) > 1 for ns in groups.values()),
      pairs, doublings, flush=True)

# Compute the full integer values before reduction; denominators need not
# be invertible modulo F(257). Every divisor of an eligible index is eligible or 1.
V = {1: t - 1}
for n in indices:
    den = prod(V[d] for d in sp.divisors(n) if d != n)
    V[n], rem = divmod(t**n - 1, den)
    assert rem == 0
blocks = [[(n, V[n]) for n in ns] for D, ns in sorted(groups.items()) if len(ns) > 1]

r = Fraction(71, 100)
R = 1/r
# Sum arcsin(r^j) over odd j, bounding Taylor coefficients from degree 5 on by 3/40.
arg_bound = (r/(1-r**2) + r**3/(6*(1-r**6))
             + 3*r**5/(40*(1-r**2)*(1-r**10)))
assert arg_bound < Fraction(31, 20)
assert R**2 / 2 < Fraction(249, 250)**2
assert 4*R < 6 and 6*R**2 < 12 and 4*R**3 < 12

def quartic(a, b, c):
    return sp.Poly.from_list([1, a, b, c, 2], x, domain=sp.ZZ)

candidates = []
no_real = 0
for a in range(-5, 6):
    for b in range(-11, 12):
        for c in range(-11, 12):
            F = quartic(a, b, c)
            if F.count_roots(-sp.oo, sp.oo) != 0:
                continue
            no_real += 1
            if F.is_irreducible:
                candidates.append((a, b, c))
print("box, no real roots, no real roots and irreducible:",
      11*23**2, no_real, len(candidates), flush=True)
print("candidates by cubic coefficient:", sorted(Counter(a for a,b,c in candidates).items()),
      flush=True)

@cache
def cyclo(n):
    return sp.cyclotomic_poly(n, x, polys=True).set_domain(sp.ZZ)

survivors = []
for a, b, c in candidates:
    M = abs((((t + a)*t + b)*t + c)*t + 2)
    for block in blocks:
        seen = {}
        for n, value in block:
            v = value % M
            for m in seen.get((-v) % M, ()):
                survivors.append((m, n, a, b, c))
            seen.setdefault(v, []).append(n)

print("candidate-pair tests, residue evaluations, opposite-residue survivors:",
      len(candidates)*pairs, len(candidates)*sum(map(len, blocks)), len(survivors), flush=True)
hits = 0
for m, n, a, b, c in survivors:
    F = quartic(a, b, c)
    S = cyclo(m) + cyclo(n)
    rem = S.rem(F)
    if not rem.is_zero:
        print("rejected (m,n,a,b,c), exact remainder:", (m,n,a,b,c), rem.as_expr())
        continue
    reverse = sp.Poly.from_list([2, c, b, a, 1], x, domain=sp.ZZ)
    Q = S.exquo(F * reverse)
    assert (Q * F * reverse - S).is_zero
    hits += 1
    print("HIT indices:", m, n, "F:", F.as_expr(), "reversal:", reverse.as_expr(),
          "quotient coefficients (descending):", Q.all_coeffs(), flush=True)
print("exact divisibility hits:", hits)
```
