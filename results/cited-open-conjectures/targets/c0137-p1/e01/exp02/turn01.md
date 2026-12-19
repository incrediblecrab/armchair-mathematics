```python
from functools import lru_cache
import sympy as s

x = s.symbols("x")

@lru_cache(None)
def phi(k):
    return s.Poly(s.cyclotomic_poly(k, x), x, domain=s.ZZ)

def lift(f, h):
    return s.Poly.from_dict({(h*i,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

def cyclo_index(f):
    d = f.degree()
    return next((k for k, v in enumerate(s.sieve.totientrange(1, 2*d*d+1), 1)
                 if v == d and phi(k) == f), None)

def power_obstruction(f, q):
    # A simple root gives an embedding Q[x]/(f) -> Q_l by Hensel.
    # A non-qth-power residue then rules out a qth root in that number field.
    coeff = list(map(int, f.all_coeffs()))
    for ell in s.primerange(3, 400):
        if (ell-1) % q:
            continue
        for r in range(1, ell):
            z = pow(r, (ell-1)//q, ell)
            if z == 1:
                continue
            v, deriv = 0, 0
            for c in coeff:
                deriv, v = (deriv*r + v) % ell, (v*r + c) % ell
            if v == 0 and deriv:
                return (ell, r, deriv, z)

for p in (7, 11, 13, 17, 19):
    f = phi(15*p)
    E = s.Poly.from_dict({(i//2,): c for (i,), c in f.terms() if i % 2 == 0},
                         x, domain=s.ZZ)
    assert 2*lift(E, 2) == f + phi(30*p)
    if p == 7:
        assert 2*lift(E, 6) == phi(315) + phi(630)
        print("seed E =", E.as_expr(), flush=True)
    unit, factors = E.factor_list()
    assert unit == 1
    C = s.Poly(1, x, domain=s.ZZ)
    cy, non = [], []
    for g, e in factors:
        k = cyclo_index(g)
        if k is None:
            non.append((g, e))
        else:
            cy.append((k, e))
            C *= phi(k)**e
    R = E.exquo(C)
    print("p =", p, "cyclotomic (index,mult) =", cy,
          "noncyclotomic (degree,mult) =", [(g.degree(), e) for g,e in non], flush=True)
    if not non:
        continue
    if sum(e for g,e in non) > 1:
        print("BASE SPLIT: n,m =", (15*p, 30*p),
              "R factors =", [(g.as_expr(),e) for g,e in non], flush=True)
        break
    split = False
    for q in (2, 3, 5):
        w = power_obstruction(R, q)
        print(" q =", q, "witness (ell,r,R'(r),r^((ell-1)/q)) =", w, flush=True)
        if p == 7 or w is None:
            H = lift(R, q)
            a, fac = H.factor_list()
            assert a == 1 and s.prod(g**e for g,e in fac) == H
            print("  exact lift factors (degree,mult) =",
                  [(g.degree(),e) for g,e in fac], flush=True)
            if sum(e for g,e in fac) > 1:
                assert w is None
                t = 1 if q == 2 else q
                assert phi(15*p*t) + phi(30*p*t) == 2*lift(C,2*t)*lift(H,2*t//q)
                print("LIFT SPLIT: n,m =", (15*p*t,30*p*t),
                      "q =", q, "R(X^q) factors =", [(g.as_expr(),e) for g,e in fac],
                      flush=True)
                split = True
                break
    if split:
        break
```
