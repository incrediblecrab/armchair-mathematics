```python
import signal
import time
from functools import lru_cache
import sympy as s

x = s.symbols("x")

@lru_cache(None)
def phi(d):
    return s.Poly(s.cyclotomic_poly(int(d), x, polys=True), x, domain=s.ZZ)

class TimeLimit(Exception):
    pass

def timeout(*_):
    raise TimeLimit

signal.signal(signal.SIGALRM, timeout)
end = time.monotonic() + 270

for p in (127, 131, 137, 139, 149, 151):
    remaining = end - time.monotonic()
    if remaining < 5:
        break
    signal.setitimer(signal.ITIMER_REAL, min(100, remaining))
    try:
        F = phi(4*p) + phi(6*p)
        assert (F.degree(), F.nth(0), F.nth(1)) == (2*(p-1), 2, 1)
        orders = sorted(d for d in set(s.divisors(p*p-1)) | set(s.divisors(p*p+1))
                        if s.totient(d) <= F.degree())
        C, H, removed = phi(1)**0, F, []
        for d in orders:
            D = phi(d)
            while H.degree() >= D.degree():
                Q, R = H.div(D, auto=False)
                if not R.is_zero:
                    break
                removed.append(int(d))
                C, H = C*D, Q
        assert F == C*H
        print("BASE", p, "indices", (4*p, 6*p), "orders tested", len(orders),
              "cyclotomic orders with multiplicity", removed, "deg H", H.degree(),
              "even roots of F mod 16", [r for r in range(0, 16, 2) if F.eval(r) % 16 == 0],
              flush=True)

        unit, factors = H.factor_list()
        product = s.Poly(unit, x, domain=s.ZZ)
        noncyclo = []
        for g, e in factors:
            product *= g**e
            if g.LC() == 1 and g.is_cyclotomic:
                raise ArithmeticError(("cyclotomic factor missed by order sieve", p, g))
            noncyclo.extend([g]*e)
        assert product == H
        print("EXACT QQ FACTORIZATION", p, "content", unit,
              "(degree, multiplicity, leading, constant)",
              [(g.degree(), e, g.LC(), g.TC()) for g, e in factors], flush=True)
        if len(noncyclo) >= 2:
            U = noncyclo[0]
            V = H.exquo(U)
            assert F == C*U*V
            print("COUNTEREXAMPLE", (4*p, 6*p), "C orders", removed,
                  "U coefficients descending", U.all_coeffs(),
                  "V coefficients descending", V.all_coeffs(), flush=True)
            break
    except TimeLimit:
        print("UNRESOLVED within time allocation:", p, flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
```
