```python
from collections import Counter
from functools import cache
from math import prod
from sympy import Poly, ZZ, cyclotomic_poly, divisors, primerange, sieve, symbols
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_rem

Y = symbols("Y")
X = Poly(Y, Y, domain=ZZ)
primes = list(primerange(11, 102))

@cache
def phi(n):
    return Poly(cyclotomic_poly(n, Y, polys=True), Y, domain=ZZ)

def split(f):
    c = f.all_coeffs()[::-1]
    return tuple(Poly.from_list(c[j::2][::-1], Y, domain=ZZ) for j in (0, 1))

def stretch(f, r):
    return Poly.from_dict({(i*r,): c for (i,), c in f.terms()}, Y, domain=ZZ)

# k <= 2*totient(k)^2, so this includes every possible cyclotomic order.
D = 2*(primes[-2]-1)
orders = [k for k, t in enumerate(sieve.totientrange(1, 2*D*D+1), 1) if t <= D]
at3 = {}
for k in orders:
    at3[k] = (3**k-1) // prod(at3[d] for d in divisors(k) if d < k)

def strip(f):
    removed = []
    value = int(f.eval(3))
    for k in orders:
        if value % at3[k]:
            continue
        h = phi(k)
        while f.degree() >= h.degree() and f.rem(h).is_zero:
            f = f.exquo(h)
            value //= at3[k]
            removed.append(k)
    return f, removed

def transfer_gcd(f, g, r):
    # Modulo the fresh prime r, g(Y^r) = g(Y)^r.
    # Since f has unit leading coefficient, a modular gcd of 1 is conclusive.
    assert abs(f.LC()) == abs(g.LC()) == 1
    A, B = ([int(c) % r for c in h.all_coeffs()] for h in (f, g))
    if len(A) == 1:
        return Poly(1, Y, domain=ZZ)
    residue = gf_pow_mod(gf_rem(B, A, r, ZZ), r, A, r, ZZ)
    if gf_gcd(A, residue, r, ZZ) == [1]:
        return Poly(1, Y, domain=ZZ)
    return f.gcd(stretch(g, r).rem(f))

degrees = Counter()
for j, s in enumerate(primes[:-1]):
    a = 5*s
    E, O = split(phi(a))
    assert E**2 - X*O**2 == phi(a)
    E0, er = strip(E)
    O0, od = strip(O)
    for r in primes[j+1:]:
        U = transfer_gcd(E0, O0, r)
        V = transfer_gcd(O0, E0, r)
        degrees[U.degree(), V.degree()] += 1
        if (s, r) == (11, 13):
            C, _ = split(phi(a*r))
            assert phi(a)*C == E*stretch(E, r) - X**((r+1)//2)*O*stretch(O, r)
            assert phi(a*r) + phi(2*a*r) == 2*stretch(C, 2)
            assert U == E0.gcd(stretch(O0, r).rem(E0))
            assert V == O0.gcd(stretch(E0, r).rem(O0))
            print("Seed (715,1430): removed orders E,O =", er, od,
                  "; stripped degrees =", (E0.degree(), O0.degree()),
                  "; rational gcds =", (U.as_expr(), V.as_expr()),
                  "; original sum degree =", 2*C.degree(), flush=True)
        if U.degree() or V.degree():
            print("HIT", s, r, U.as_expr(), V.as_expr(), flush=True)

print("Pairs tested:", sum(degrees.values()), "; (deg U, deg V) histogram:", dict(degrees))
```
