```python
import signal
import sympy as s
from time import monotonic

x = s.symbols("x")
one = s.Poly(1, x, domain=s.ZZ)

def phi(n):
    return s.Poly(s.cyclotomic_poly(n, x), x, domain=s.ZZ)

def lift(f, k):
    return s.Poly.from_dict({(i*k,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

def witness(h, r):
    # A simple root lifts to Q_p by Hensel. Its non-rth-power residue
    # proves that a root of h is not an rth power in its number field.
    coeff = list(map(int, h.all_coeffs()))
    for p in s.primerange(3, 500):
        if (p - 1) % r:
            continue
        for a in range(2, p):
            if pow(a, (p - 1)//r, p) == 1:
                continue
            v, d = 0, 0
            for c in coeff:
                v, d = (v*a + c) % p, (d*a + v) % p
            if v == 0 and d != 0:
                return p, a, d, pow(a, (p - 1)//r, p)

def certificate(q, L, C, U, V, k):
    n = 15*q*L
    stripped = (phi(n) + phi(2*n)).exquo(lift(C, 2*L))
    assert U.degree() > 0 and V.degree() > 0
    assert stripped == 2*lift(U, k)*lift(V, k)
    print("SPLIT VERIFIED: n,m =", (n, 2*n), "removed = C(x^(2L)), C =", C.as_expr())
    print("stripped = 2 U(x^k) V(x^k), k =", k)
    print("U =", U.as_expr(), "\nV =", V.as_expr(), flush=True)

def test(q):
    f = phi(15*q)
    E = s.Poly.from_dict({(i//2,): c for (i,), c in f.terms() if i % 2 == 0},
                         x, domain=s.ZZ)
    assert E.degree() == 4*(q-1) and 2*lift(E, 2) == f + phi(30*q)
    if q == 7:
        assert phi(315) + phi(630) == 2*lift(E, 6)
        print("(315,630): exact identity with 2E(x^6) verified; E =", E.as_expr(), flush=True)

    scalar, factors = E.factor_list()
    assert scalar == 1
    C, surviving = one, []
    for g, e in factors:
        if g.is_cyclotomic:
            C *= g**e
        else:
            surviving.extend([g]*e)
    H = E.exquo(C)
    print("q =", q, "cyclotomic factors =", [(str(g.as_expr()), e) for g, e in factors
                                            if g.is_cyclotomic],
          "surviving degrees =", [g.degree() for g in surviving], flush=True)
    if not surviving:
        return False
    if len(surviving) > 1:
        u = surviving[0]
        L = 3 if q == 7 else 1
        certificate(q, L, C, u, H.exquo(u), 2*L)
        return True

    for r in (2, 3, 5):
        w = witness(H, r)
        if q == 7 or w is None:
            P = lift(H, r)
            scalar, fac = P.factor_list()
            assert scalar == 1
            print("  r =", r, "exact (degree,multiplicity) =", [(g.degree(), e) for g, e in fac],
                  "witness (p,a,H'(a),a^((p-1)/r)) mod p =", w, flush=True)
            if sum(e for g, e in fac) > 1:
                assert w is None
                u = fac[0][0]
                L = 5 if r == 5 else 3
                certificate(q, L, C, u, P.exquo(u), (2*L)//r)
                return True
        else:
            print("  r =", r, "irreducible degree", r*H.degree(), "witness =", w, flush=True)
    return False

class TimeBudget(Exception):
    pass

def stop(*_):
    raise TimeBudget

signal.signal(signal.SIGALRM, stop)
signal.alarm(275)
start = monotonic()
try:
    for q in s.primerange(7, 44):
        if test(q):
            break
except TimeBudget:
    print("Time budget reached during q =", q)
finally:
    signal.alarm(0)
    print("Elapsed seconds:", round(monotonic() - start, 2))
```
