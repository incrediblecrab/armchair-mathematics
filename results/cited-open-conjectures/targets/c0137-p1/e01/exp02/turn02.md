```python
import signal
import time
from functools import lru_cache
import sympy as s
from sympy.external.gmpy import GROUND_TYPES

x = s.symbols("x")
end = time.monotonic() + 265

@lru_cache(None)
def phi(k):
    return s.cyclotomic_poly(k, x, polys=True).set_domain(s.ZZ)

def lift(f, h):
    return s.Poly.from_dict({(h*i,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

@lru_cache(None)
def candidates(d):
    return [k for k, v in enumerate(s.sieve.totientrange(1, 2*d*d+1), 1) if v == d]

def index(f):
    return next((k for k in candidates(f.degree()) if phi(k) == f), None)

def witnesses(f):
    a = list(map(int, f.all_coeffs()))
    found = {}
    for ell in s.primerange(3, 1000):
        qs = [q for q in (2, 3, 5) if q not in found and (ell-1) % q == 0]
        if not qs:
            continue
        for r in range(1, ell):
            possible = [q for q in qs if pow(r, (ell-1)//q, ell) != 1]
            if not possible:
                continue
            v = 0
            for c in a:
                v = (v*r+c) % ell
            if v:
                continue
            d = 0
            for i, c in enumerate(a[:-1]):
                d = (d*r+(len(a)-1-i)*c) % ell
            if d:
                for q in possible:
                    found[q] = (ell, r)
                    qs.remove(q)
                if not qs:
                    break
        if len(found) == 3:
            break
    return found

def check(p):
    A = phi(15*p)
    E = s.Poly.from_dict({(i//2,): c for (i,), c in A.terms() if i%2 == 0},
                         x, domain=s.ZZ)
    assert 2*lift(E, 2) == A + phi(30*p)
    u, fs = E.factor_list()
    assert u == 1
    C = s.Poly(1, x, domain=s.ZZ)
    non, cy = [], []
    for g, e in fs:
        k = index(g)
        if k is None:
            non.append((g, e))
        else:
            C *= g**e
            cy.append((k, e))
    R = E.exquo(C)
    assert R == s.prod((g**e for g, e in non), start=s.Poly(1, x, domain=s.ZZ))
    if sum(e for g, e in non) > 1:
        print("BASE COUNTEREXAMPLE", (15*p, 30*p), "cyclotomics of E", cy,
              "R factors", [(g.as_expr(), e) for g, e in non], flush=True)
        return True
    if not non:
        print(p, "constant remainder 2 at all heights; cyclotomics of E", cy, flush=True)
        return False
    ws = witnesses(R)
    for q in (2, 3, 5):
        if q in ws:
            continue
        H = lift(R, q)
        u, factors = H.factor_list()
        assert u == 1 and s.prod(g**e for g, e in factors) == H
        if sum(e for g, e in factors) > 1:
            t = 1 if q == 2 else q
            n = 15*p*t
            assert phi(n) + phi(2*n) == 2*lift(C, 2*t)*lift(H, 2*t//q)
            print("LIFT COUNTEREXAMPLE", (n, 2*n), "cyclotomics of E", cy,
                  "q", q, "R(X^q) factors", [(g.as_expr(), e) for g,e in factors],
                  flush=True)
            return True
        ws[q] = "irreducible by exact factorization"
    print(p, "cyclotomics", cy, "deg R", R.degree(), "witnesses q=2,3,5",
          [ws[q] for q in (2,3,5)], flush=True)
    return False

class TimeLimit(Exception):
    pass

def expired(*_):
    raise TimeLimit

signal.signal(signal.SIGALRM, expired)
print("SymPy arithmetic:", GROUND_TYPES, flush=True)
for p in s.primerange(23, 128):
    remaining = end - time.monotonic()
    if remaining < 1:
        break
    signal.setitimer(signal.ITIMER_REAL, min(18, remaining))
    try:
        if check(p):
            break
    except TimeLimit:
        print(p, "unresolved within per-prime time limit", flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
```
