```python
from math import prod
import numpy as np
from sympy import Poly, ZZ, cyclotomic_poly, primerange, sieve, symbols

x = symbols("x")
one = Poly(1, x, domain=ZZ)
A = cyclotomic_poly(1155, x, polys=True)
E = Poly.from_list(A.all_coeffs()[::2], x, domain=ZZ)

def lift(f, h):
    return Poly.from_dict({(i*h,): c for (i,), c in f.terms()}, x, domain=ZZ)

for k in (1, 3, 5, 7, 11):
    S = cyclotomic_poly(1155*k, x, polys=True) + cyclotomic_poly(2310*k, x, polys=True)
    assert S == 2*lift(E, 2*k)
    print("verified (k,n,m,degree):", (k, 1155*k, 2310*k, S.degree()), flush=True)

unit, factors = E.factor_list()
assert unit == 1 and prod((f**e for f, e in factors), start=one) == E
print("E factorization over Q (degree,multiplicity):",
      [(f.degree(), e) for f, e in factors], flush=True)

degrees = {f.degree() for f, e in factors}
indices = {d: [] for d in degrees}
for j, d in enumerate(sieve.totientrange(1, 2*max(degrees)**2 + 1), 1):
    if d in degrees and j <= 2*d*d:
        indices[d].append(j)

removed, remaining = [], []
for f, e in factors:
    candidates = indices[f.degree()]
    matches = [j for j in candidates if f == cyclotomic_poly(j, x, polys=True)]
    print("cyclotomic comparison (degree,indices tested,matches):",
          (f.degree(), len(candidates), matches), flush=True)
    if matches:
        removed.append((matches[0], e))
    else:
        remaining.append((f, e))
G = prod((f**e for f, e in remaining), start=one)
print("removed:", removed, "degree G:", G.degree(), "G(2):", G.eval(2), flush=True)

if sum(e for f, e in remaining) > 1:
    U = remaining[0][0]
    V = G.exquo(U)
    print("k=1: stripped sum = 2 U(x^2)V(x^2)")
    print("U descending coefficients:", U.all_coeffs())
    print("V descending coefficients:", V.all_coeffs())
elif not remaining:
    print("All five stripped sums are 2.")
else:
    # A simple root t gives an embedding Q[x]/G -> Q_p by Hensel.
    # A non-rth-power residue t rules out an rth power in this field.
    pending = {2, 3, 5, 7, 11}
    cs = list(map(int, G.all_coeffs()))
    ds = list(map(int, G.diff().all_coeffs()))

    def horner(coeffs, t, p):
        v = 0
        for c in coeffs:
            v = (v*t + c) % p
        return v

    for p in primerange(3, 4000):
        relevant = sorted(r for r in pending if (p-1) % r == 0)
        if not relevant:
            continue
        a = np.arange(1, p, dtype=np.int64)
        v = np.zeros_like(a)
        for c in cs:
            v = (v*a + c % p) % p
        for t in map(int, a[v == 0]):
            assert horner(cs, t, p) == 0
            d = horner(ds, t, p)
            if d:
                for r in relevant:
                    h = pow(t, (p-1)//r, p)
                    if r in pending and h != 1:
                        print("witness (r,p,t,G(t),G'(t),t^((p-1)/r)), residues mod p:",
                              (r, p, t, 0, d, h), flush=True)
                        pending.remove(r)
        if not pending:
            break
    print("unresolved prime lifts:", sorted(pending))
```
