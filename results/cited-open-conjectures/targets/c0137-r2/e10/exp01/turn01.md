```python
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt, prod
import sympy as s

x = s.symbols("x")

def phi(j):
    return s.Poly(s.cyclotomic_poly(j, x), x, domain=s.ZZ)

# If f is irreducible and nonreciprocal, Res(f,f*) is a nonzero integer.
# Put M=prod max(1,|a|), rho_a=min(|a|,1/|a|) over its roots a.
# In prod_{a,b}|1-ab|, separate b=conj(a). Bounding the other terms by
# 2 max(1,|a|) max(1,|b|) gives
#   1 <= 2^(d*d) M^(2*d) prod_a(1-rho_a).
# In the Mobius product for |Res(f,Phi_j)| there are 2^(omega(j)-1)
# terms of each sign. After extracting M^phi(j), each numerator term
# is >= prod_a(1-rho_a), and each denominator term is <= 2^d.
# Hence unit resultant implies h=2*phi(j)/2^omega(j)
# <= 2*d + d*(d+1)*log(2)/log(M). No unequal-degree assumption.
# For constant 1, Smyth's nonreciprocal bound gives M >= plastic number
# > 33/25, whose fifth power exceeds 4. For constant 2, M >= 2.
assert 33**3 - 33*25**2 - 25**3 < 0 and 33**5 > 4*25**5

def bounded_indices(B):
    out = {}
    def odd_part(n, D, h, start):
        assert n not in out
        out[n] = (D, h)
        for p in s.primerange(start, 2*(B//h)+2):
            u, v, w = n*p, D*(p-1), h*((p-1)//2)
            while w <= B:
                odd_part(u, v, w, p+1)
                u, v, w = u*p, v*p, w*p
    odd_part(1, 1, 2, 3)
    t = 1
    while t <= B:
        odd_part(2*t, t, t, 3)
        t *= 2
    del out[1]
    return out

mirror = sorted({int(r) for k in range(1,7)
                 for r in s.divisors(2**k-1) if r > 1})
print("Nonunit mirror orders:", mirror)
for r in mirror:
    S = phi(r) + phi(2*r)
    c, fac = S.factor_list()
    rebuilt = s.Poly(c, x, domain=s.ZZ)
    residual = rebuilt
    cyclo = []
    for g, e in fac:
        rebuilt *= g**e
        if g.is_cyclotomic:
            d = g.degree()
            k = next(k for k in range(1, 2*d*d+1)
                     if s.totient(k) == d and phi(k) == g)
            cyclo.append((k,e))
        else:
            assert g.is_irreducible
            residual *= g**e
    assert rebuilt == S
    print("mirror", (r,2*r), "cyclotomics(index,multiplicity)", cyclo,
          "exact residual", residual.as_expr())

def endpoints(n):
    F = s.factorint(n)
    plus = next(iter(F)) if len(F) == 1 else 1
    if n & 1:
        minus = 1
    elif len(F) == 1:
        minus = 2
    elif F[2] == 1 and len(F) == 2:
        minus = next(p for p in F if p != 2)
    else:
        minus = 1
    return plus, minus

def square_divisors(v):
    return [a for a in range(1,isqrt(v)+1) if v % (a*a) == 0]

for d, c, B in [(4,1,57), (6,1,116), (6,2,54)]:
    inds = bounded_indices(B)
    groups = defaultdict(list)
    for n, (D,h) in inds.items():
        assert D == s.totient(n) and (h << len(s.factorint(n))) == 2*D
        if D >= 2*d:  # Both f and its distinct reversal must divide S.
            groups[D].append(n)
    ep = {n:endpoints(n) for ns in groups.values() for n in ns}
    patterns = Counter()
    pairs = active = 0
    for ns in groups.values():
        if len(ns) >= 2:
            active += len(ns)
        for n,m in combinations(ns,2):
            pairs += 1
            u,v = ep[n]
            w,z = ep[m]
            for a in square_divisors(u+w):
                for b in square_divisors(v+z):
                    # f(1) and f(-1) have the same parity; both positive.
                    if (a-b) % 2 == 0:
                        patterns[a,b] += 1
    print("class(degree,constant)", (d,c), "certified h <=", B,
          "indices before degree filter", len(inds), "max index", max(inds),
          "max totient", max(D for D,h in inds.values()),
          "indices in nontrivial eligible groups", active,
          "distinct-index pairs", pairs, "endpoint patterns", len(patterns),
          "most frequent", patterns.most_common(10))
```
