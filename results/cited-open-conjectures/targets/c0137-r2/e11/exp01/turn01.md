```python
from collections import Counter, defaultdict
from ctypes.util import find_library
from functools import lru_cache
from importlib.util import find_spec
from itertools import combinations
from math import comb
from shutil import which
import warnings
import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
x, t = sp.symbols("x t")
N = 33000
phi = list(range(N))
omega = [0] * N
for p in range(2, N):
    if phi[p] == p:
        for j in range(p, N, p):
            phi[j] -= phi[j] // p
            omega[j] += 1

fibers = defaultdict(list)
for j in range(2, N):
    if phi[j] >= 16 and 2 * phi[j] < 194 * (1 << omega[j]):
        fibers[phi[j]].append(j)

pairs = [(d, n, m) for d, js in sorted(fibers.items())
         for n, m in combinations(js, 2)]
rs = [r for r in range(3, 256, 2)
      if any((2**e - 1) % r == 0 for e in range(1, 9))]
exceptional = {(phi[r], r, 2*r) for r in rs if phi[r] >= 16}
assert exceptional <= set(pairs)
print("eligible indices, occupied fibers, paired fibers, unordered pairs:",
      sum(map(len, fibers.values())), len(fibers),
      sum(len(js) >= 2 for js in fibers.values()), len(pairs))
print("largest eligible index, largest paired totient:",
      max(map(max, fibers.values())), max(d for d, _, _ in pairs))
print("pair counts by totient interval:",
      [(a, b, sum(a <= d <= b for d, _, _ in pairs))
       for a, b in [(16,48),(49,96),(97,192),(193,384),(385,768),
                    (769,1536),(1537,3072),(3073,6208)]])
print("all possible nonunit r:", rs, "with D>=16:", sorted(exceptional))
print("available algebra backends:", {k: v for k, v in [
    ("python-flint", find_spec("flint") is not None),
    ("libflint", find_library("flint")), ("gp", which("gp"))]})
 
def lift(g):
    k = g.degree()
    a = [0] * (2*k + 1)
    for (i,), c in g.terms():
        for u in range(i + 1):
            a[k-i+2*u] += int(c) * comb(i, u)
    return sp.Poly.from_list(a[::-1], gens=x, domain=sp.ZZ)

@lru_cache(None)
def trace(n):
    f = sp.cyclotomic_poly(n, x, polys=True)
    k = f.degree() // 2
    L0 = sp.Poly(2, t, domain=sp.ZZ)
    L1 = sp.Poly(t, t, domain=sp.ZZ)
    T = sp.Poly(f.nth(k), t, domain=sp.ZZ)
    for i in range(1, k+1):
        T += L1.mul_ground(f.nth(k+i))
        L0, L1 = L1, L1 * sp.Poly(t, t, domain=sp.ZZ) - L0
    assert lift(T) == f
    return T

def admits_eight(T, p):
    bits = 1
    for g, e in T.set_modulus(p).factor_list()[1]:
        k = g.degree()
        if k <= 8:
            for _ in range(min(e, 8 // k)):
                bits = (bits | bits << k) & 511
            if bits & 256:
                return True
    return False

sample = [q for q in pairs if q[0] <= 48 or q in exceptional]
counts = Counter()
examples = {}
for d, n, m in sample:
    T = trace(n) + trace(m)
    counts["pairs"] += 1
    if not admits_eight(T, 3):
        counts["excluded_mod_3"] += 1
        continue
    if not admits_eight(T, 5):
        counts["excluded_mod_5_after_3"] += 1
        continue
    counts["factored_over_Q"] += 1
    for G, e in T.factor_list()[1]:
        if G.degree() != 8:
            continue
        counts["irreducible_trace_octics_with_multiplicity"] += e
        H = lift(G)
        fac = H.factor_list()[1]
        if len(fac) == 1:
            assert fac[0][0].degree() == 16 and fac[0][1] == 1
            key = "cyclotomic_lift" if fac[0][0].is_cyclotomic else "irreducible_noncyclotomic_lift"
            counts[key] += e
            examples.setdefault(key, (n, m, G.as_expr(), H.as_expr()))
            continue
        assert sorted((f.degree(), a) for f, a in fac) == [(8, 1), (8, 1)]
        f, g = (v[0] for v in fac)
        rev = sp.Poly.from_list(f.all_coeffs()[::-1], gens=x)
        assert rev.monic() == g.monic() and f.monic() != g.monic()
        S = sp.cyclotomic_poly(n, x, polys=True) + sp.cyclotomic_poly(m, x, polys=True)
        scalar, ff = S.factor_list()
        C = sp.Poly(1, x, domain=sp.ZZ)
        for v, a in ff:
            if v.is_cyclotomic:
                C *= v**a
        R = S.exquo(C)
        assert C * R == S and not R.rem(f) and not R.rem(g)
        print("COUNTEREXAMPLE:", (n, m), "trace factor:", G.as_expr(),
              "reversed octics:", f.as_expr(), g.as_expr(),
              "cyclotomic part:", C.as_expr(), "residual:", R.as_expr(),
              "full factorization:", scalar, [(v.as_expr(), a) for v, a in ff],
              flush=True)
        counts["split_lifts"] += e
print("exact audit (D<=48 union all possible nonunit exceptions with D>=16):",
      dict(counts))
print("first example of each nonsplit lift type:", examples)
print("pairs not yet audited:", len(pairs) - len(sample))
```
