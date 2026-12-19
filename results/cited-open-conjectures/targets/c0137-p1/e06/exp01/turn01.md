```python
import time
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm

import sympy as s
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_monic, gf_sqf_p

start = time.monotonic()
X, Y = s.symbols("X Y")

@lru_cache(None)
def phi(n):
    return s.Poly(s.cyclotomic_poly(n, X), X, domain=ZZ)

@lru_cache(None)
def terms(n):
    return [(e, int(c)) for (e,), c in phi(n).terms()]

def kernel(a, b):
    A, B = phi(a).degree(), phi(b).degree()
    u, v = B // gcd(A, B), A // gcd(A, B)
    H = defaultdict(int)
    for i, ci in terms(a):
        for j, cj in terms(b):
            H[i+j, 2*u*i] += ci*cj
            H[i+j, 2*v*j] += ci*cj
    return {e: c for e, c in H.items() if c}

def specialize(H, h):
    d = defaultdict(int)
    for (i, j), c in H.items():
        d[(i+h*j,)] += c
    return s.Poly.from_dict(dict(d), X, domain=ZZ)

def cyclo_order(f):
    if f.LC() != 1 or not f.is_cyclotomic:
        return None
    d = f.degree()
    # phi(r)^2 >= r/2, by the prime-power product formula.
    return next(r for r in range(1, 2*d*d+1)
                if int(s.totient(r)) == d and phi(r) == f)

H0 = kernel(5, 7)
P0 = s.Poly.from_dict(H0, (X, Y), domain=ZZ)
c0, fs0 = P0.factor_list()
assert P0 == s.Poly(c0, X, Y, domain=ZZ) * s.prod(f**e for f, e in fs0)
print("H(5,7): content, irreducible (X-degree,Y-degree,multiplicity):",
      c0, [(f.degree(X), f.degree(Y), e) for f, e in fs0], flush=True)

S = specialize(H0, 3).exquo(phi(5)*phi(7))
assert S == phi(95) + phi(91)
c, fs = S.factor_list()
stripped = S
noncyc = []
removed = []
for f, e in fs:
    r = cyclo_order(f)
    if r is None:
        noncyc.append((f, e))
    else:
        removed.append((r, e))
        stripped = stripped.exquo(phi(r)**e)
assert stripped == s.Poly(c, X, domain=ZZ) * s.prod(f**e for f, e in noncyc)
print("(95,91): degree, content, removed (order,multiplicity), remaining (degree,LC,multiplicity):",
      S.degree(), c, removed, [(f.degree(), f.LC(), e) for f, e in noncyc], flush=True)
if sum(e for f, e in noncyc) > 1:
    print("EXACT COUNTEREXAMPLE:", c, [(f.as_expr(), e) for f, e in noncyc], flush=True)

# H(0,Y)=2; its leading X-coefficient is 2Y^(2*lcm(A,B)).
# Thus no Y-only factor exists and X-degrees are preserved at Y=1.
# H(X,1)=2 Phi_a Phi_b, so a proper split MUST have X-degrees A,B.
# A single full-degree finite-field fiber with no subset of irreducible
# degrees summing to min(A,B) therefore certifies the complete Q-factorization
# of H (one irreducible factor, up to content).
def fiber_degrees(H, D, p, t):
    coeff = [0]*(D+1)
    powers = {j: pow(t, j, p) for i, j in H}
    for (i, j), c in H.items():
        coeff[D-i] += c*powers[j]
    f = [ZZ(z % p) for z in coeff]
    assert f[0]
    f = gf_monic(f, p, ZZ)[1]
    if not gf_sqf_p(f, p, ZZ):
        return None
    ds = []
    for block, d in gf_ddf_zassenhaus(f, p, ZZ):
        ds.extend([d]*((len(block)-1)//d))
    assert sum(ds) == D
    return sorted(ds)

def excludes(ds, target):
    bits = 1
    for d in ds:
        bits |= bits << d
    return not ((bits >> target) & 1)

probes = [(p, int(s.primitive_root(p))) for p in
          (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)]
pairs = sorted(combinations(range(2, 31), 2),
               key=lambda ab: (sum(phi(i).degree() for i in ab)
                               + 2*lcm(*(phi(i).degree() for i in ab)), ab))
hard = []
counts = Counter()
done = 0
for a, b in pairs:
    if time.monotonic() - start > 240:
        break
    A, B = phi(a).degree(), phi(b).degree()
    H = kernel(a, b)
    for p, t in probes:
        ds = fiber_degrees(H, A+B, p, t)
        if ds is not None and excludes(ds, min(A, B)):
            counts[p] += 1
            if (a, b) == (5, 7):
                print("H(5,7) degree obstruction: p,t,degrees =", p, t, ds, flush=True)
            break
    else:
        hard.append((a, b))
    done += 1

print("Base scan: processed / total =", done, "/", len(pairs),
      "; certified irreducible =", sum(counts.values()),
      "; first-witness prime counts =", sorted(counts.items()))
print("Processed but unresolved (not evidence of a split):", hard)
print("Next pair in degree order:", pairs[done:done+1], flush=True)
```
