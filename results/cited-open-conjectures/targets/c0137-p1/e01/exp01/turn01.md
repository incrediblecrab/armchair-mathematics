```python
from math import lcm, prod
import sympy as s

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

one = P(1)
def phi(n):
    return P(s.cyclotomic_poly(n, x))

def inflate(f, k):
    return s.Poly.from_dict({(i*k,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

def signature(factors):
    return [(g.degree(), e) for g, e in factors]

def witness(R, p, q):
    coeff = list(map(int, R.all_coeffs()))
    for ell in s.primerange(3, 3000):
        if (ell-1) % q:
            continue
        for r in range(2, ell):
            if ((1+r)*(1+pow(r, p, ell)) - pow(r, (p+1)//2, ell)) % ell:
                continue
            power = pow(r, (ell-1)//q, ell)
            if power == 1:
                continue
            v = dv = 0
            for c in coeff:
                dv, v = (dv*r + v) % ell, (v*r + c) % ell
            if v == 0 and dv:
                return ell, r, dv, power
    return None

def certificate(p, q, C, factors):
    L = lcm(2, q)
    n = 3*p*(L//2)
    U, e = factors[0]
    V = U**(e-1) * prod((g**m for g, m in factors[1:]), start=one)
    assert U.degree() > 0 and V.degree() > 0
    assert phi(n) + phi(2*n) == 2*inflate(C, L)*inflate(U*V, L//q)
    print("COUNTEREXAMPLE n,m,L,q =", n, 2*n, L, q)
    print("cyclotomic product C(x^L), C =", C.as_expr())
    print("noncyclotomic part = 2 U(x^(L/q)) V(x^(L/q))")
    print("U =", U.as_expr(), "\nV =", V.as_expr(), flush=True)

for p in [29, 11] + [v for v in s.primerange(5, 48) if v not in (29, 11)]:
    A = P((1+x)*(1+x**p) - x**((p+1)//2))
    B = A.exquo(phi(3))
    predicted_C = phi(12) if p % 24 in (5, 19) else one
    R = B.exquo(predicted_C)
    assert phi(3*p) + phi(6*p) == 2*inflate(B, 2)

    unit, rf = R.factor_list()
    assert unit == 1
    C = predicted_C * prod((g**e for g, e in rf if g.is_cyclotomic), start=one)
    nf = [(g, e) for g, e in rf if not g.is_cyclotomic]
    R = B.exquo(C)
    print("p =", p, "removed C =", C.as_expr(), "base noncyclotomic factors =", signature(nf), flush=True)

    if p in (29, 11):
        n = 261 if p == 29 else 363
        L = 2*(n//(3*p))
        assert phi(n) + phi(2*n) == 2*inflate(C, L)*inflate(R, L)
        print("direct pair identity:", (n, 2*n), "L =", L, "noncyclotomic degree =", L*R.degree())
        print("R =", R.as_expr())
    if not nf:
        print("all tower heights have noncyclotomic part 2")
        continue
    if sum(e for g, e in nf) > 1:
        certificate(p, 1, C, nf)
        break

    if p == 29:
        print("at 4 mod 7: R, R', 4^((7-1)/3) =",
              int(R.eval(4)) % 7, int(R.diff().eval(4)) % 7, pow(4, 2, 7))

    unresolved = []
    for q in (2, 3, p):
        if not (q == 2 and p in (29, 11)):
            w = witness(R, p, q)
            if w:
                print(" q =", q, "simple nonpower witness (ell,r,R'(r),r^((ell-1)/q)) =", w)
                continue
        if q*R.degree() > 160:
            unresolved.append(q)
            continue
        unit, fs = inflate(R, q).factor_list()
        assert unit == 1
        print(" q =", q, "exact Q-factorization (degree,multiplicity) =", signature(fs))
        if sum(e for g, e in fs) > 1:
            certificate(p, q, C, fs)
            break
    else:
        print("unresolved tower primes:", unresolved, flush=True)
        continue
    break
```
