```python
import signal
from functools import lru_cache
import sympy as s

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

x = s.symbols("x")
def poly(d):
    return s.Poly.from_dict(d, x, domain=s.ZZ)

one = poly({(0,): 1})

def phi(n):
    return s.cyclotomic_poly(n, x, polys=True).set_domain(s.ZZ)

def lift(f, k):
    return poly({(i*k,): c for (i,), c in f.terms()})

def factor(f):
    if fmpz_poly is None:
        c, fs = f.factor_list()
    else:
        c, raw = fmpz_poly([int(v) for v in reversed(f.all_coeffs())]).factor()
        fs = [(poly({(i,): int(v) for i, v in enumerate(g.coeffs()) if v}), int(e))
              for g, e in raw]
    assert c == 1 and s.prod((g**e for g, e in fs), start=one) == f
    return fs

@lru_cache(None)
def candidate_orders(d, lower=2):
    # Enumerate exactly the integers of totient d by their smallest prime power.
    out = [1] if d == 1 else []
    for b in s.divisors(d):
        p = b + 1
        if p < lower or not s.isprime(p):
            continue
        t, pk = b, p
        while d % t == 0:
            out.extend(pk*n for n in candidate_orders(d//t, p+1))
            t, pk = t*p, pk*p
    return tuple(out)

def cyclo_order(f):
    v = abs(int(f.eval(2)))
    for n in candidate_orders(f.degree()):
        if (v <= 1 or pow(2, n, v) == 1) and phi(n) == f:
            return n
    return None

def witnesses(q, H):
    coeff = list(map(int, H.all_coeffs()))
    found = {}
    for p in s.primerange(3, 1500):
        rs = [r for r in (2, 3, 5) if r not in found and (p-1) % r == 0]
        if not rs:
            continue
        for a in range(2, p):
            b = pow(a, q, p)
            A = lambda z: (z**4 - z*z + 1) % p
            B = lambda z: ((z-1)**2*(z+1)) % p
            # This sparse numerator equals Phi_15(Y)*E(Y).
            if (A(a)*A(b) - pow(a, (q+1)//2, p)*B(a)*B(b)) % p:
                continue
            usable = [r for r in rs if r not in found and pow(a, (p-1)//r, p) != 1]
            if not usable:
                continue
            v = d = 0
            for c in coeff:
                d, v = (d*a + v) % p, (v*a + c) % p
            if v == 0 and d:
                for r in usable:
                    found[r] = (p, a)
            if len(found) == 3:
                return found
    return found

def show_split(q, L, C, U, V, k):
    n = 15*q*L
    assert min(U.degree(), V.degree()) > 0
    assert (phi(n) + phi(2*n)).exquo(lift(C, 2*L)) == 2*lift(U, k)*lift(V, k)
    print("SPLIT VERIFIED", (n, 2*n), "k =", k,
          "C,U,V (coefficients highest degree first):",
          [f.all_coeffs() for f in (C, U, V)], flush=True)

class Budget(Exception):
    pass

def stop(*_):
    raise Budget

signal.signal(signal.SIGALRM, stop)
signal.alarm(275)
done = []
print("Factorization backend:", "python-flint" if fmpz_poly else "SymPy", flush=True)
try:
    for q in s.primerange(47, 252):
        f = phi(15*q)
        E = poly({(i//2,): c for (i,), c in f.terms() if i % 2 == 0})
        assert E.degree() == 4*(q-1) and 2*lift(E, 2) == f + phi(30*q)
        C, orders, surv = one, [], []
        for g, e in factor(E):
            n = cyclo_order(g)
            if n is None:
                surv.extend([g]*e)
            else:
                orders.append((n, e))
                C *= g**e
        H = E.exquo(C)
        if len(surv) > 1:
            show_split(q, 1, C, surv[0], H.exquo(surv[0]), 2)
            break
        if not surv:
            print("q =", q, "stripped part = 2; removed orders:", orders, flush=True)
            done.append(q)
            continue
        w = witnesses(q, H)
        for r in (2, 3, 5):
            if r not in w:
                P = lift(H, r)
                fs = factor(P)
                if len(fs) != 1 or fs[0][1] != 1:
                    L = {2: 1, 3: 3, 5: 5}[r]
                    U = fs[0][0]
                    show_split(q, L, C, U, P.exquo(U), 2*L//r)
                    break
                w[r] = "exact factorization"
        else:
            print("q =", q, "removed (order,multiplicity) =", orders,
                  "deg H =", H.degree(), "witnesses for 2,3,5 =", [w[r] for r in (2,3,5)],
                  flush=True)
            done.append(q)
            continue
        break
except Budget:
    print("Time limit during q =", q, flush=True)
finally:
    signal.alarm(0)
    print("Completed without a split:", done)
```
