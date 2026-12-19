```python
import math
import signal
import time
from functools import lru_cache

import sympy as s
from sympy.external.gmpy import GROUND_TYPES

x, t = s.symbols("x t")
T = s.Poly(t, t, domain=s.ZZ)
one = T**0
L = [2*one, T]
limit = 509
while len(L) <= (limit + 1)//2:
    L.append(T*L[-1] - L[-2])

# If phi(k) <= limit+1, k has at most five distinct prime divisors:
# six would give phi(k) >= 1*2*4*6*10*12. Hence k/phi(k) <= 77/16 < 5.
B = 5*(limit + 1)
phi = list(range(B + 1))
mu = [1]*(B + 1)
for q in s.primerange(2, B + 1):
    for k in range(q, B + 1, q):
        phi[k] -= phi[k]//q
        mu[k] *= -1
    for k in range(q*q, B + 1, q*q):
        mu[k] = 0

def torsion_zero(k, terms):
    # Sum of |F(zeta)|^2 over all primitive kth roots, using Ramanujan sums.
    total = phi[k]*sum(c*c for _, c in terms)
    for i, (a, c) in enumerate(terms):
        for b, e in terms[:i]:
            h = k//math.gcd(k, a-b)
            total += 2*c*e*(phi[k]//phi[h])*mu[h]
    assert total >= 0
    return total == 0

@lru_cache(None)
def cyclo_trace(k):
    f = s.cyclotomic_poly(k, x, polys=True)
    d = f.degree()//2
    return f.nth(d)*one + sum((f.nth(d+i)*L[i] for i in range(1, d+1)), 0*one)

def square_witnesses(H):
    coeff = list(map(int, H.all_coeffs()))
    found = [None]*3
    for q in s.primerange(3, 402):
        cc = [c % q for c in coeff]
        for b in range(q):
            v, deriv = 1, 0
            for c in cc[1:]:
                v, deriv = (v*b+c) % q, (deriv*b+v) % q
            if v or not deriv:
                continue
            for i, a in enumerate((b+2, b-2, b*b-4)):
                if found[i] is None and pow(a % q, (q-1)//2, q) == q-1:
                    found[i] = (q, b)
            if all(found):
                return found
    return found

def run(p):
    j = (p+1)//2
    terms = [(p+1, 1), (p, 1), (j, -1), (1, 1), (0, 1)]
    S = s.cyclotomic_poly(3*p, x, polys=True) + s.cyclotomic_poly(6*p, x, polys=True)
    D = s.Poly(x**4+x**2+1, x)
    assert (S*D).as_dict() == {(2*a,): 2*c for a, c in terms}
    J = (L[j] + L[j-1] - one).exquo(T+one)

    # Strip all torsion factors in y=x^2, including multiplicity.
    C = {}
    H0 = J
    for k in range(1, 5*(p+1)+1):
        if phi[k] > p+1 or not torsion_zero(k, terms):
            continue
        deriv, mult = terms, 0
        while torsion_zero(k, deriv):
            mult += 1
            deriv = [(a-1, c*a) for a, c in deriv if a]
        mult -= int(k == 3)  # denominator y^2+y+1
        if mult:
            assert k > 2 and mult > 0
            C[k] = mult
            H0 = H0.exquo(cyclo_trace(k)**mult)
    lc, factors = H0.factor_list()
    assert lc == 1
    data = [(h.degree(), e, square_witnesses(h)) for h, e in factors]
    print("p", p, "cyclo_y", C, "trace(deg,mult; nonsquare witnesses for +2,-2,product)", data, flush=True)
    if sum(e for _, e in factors) > 1:
        print("COUNTEREXAMPLE: trace factors", [(h.as_expr(), e) for h,e in factors], flush=True)
        return True
    if any(not all(w) for _, _, w in data):
        print("QUARTIC UNRESOLVED", p, flush=True)
    return False

class Budget(Exception):
    pass

def expired(*_):
    raise Budget()

signal.signal(signal.SIGALRM, expired)
start = time.monotonic()
print("SymPy", s.__version__, "ground types", GROUND_TYPES, flush=True)
for p in [5, 7, 19, 241, *s.primerange(242, limit+1)]:
    left = 255 - (time.monotonic()-start)
    if left < 2:
        break
    signal.setitimer(signal.ITIMER_REAL, min(left, 18))
    try:
        if run(p):
            break
    except Budget:
        print("time cap, not certified:", p, flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
```
