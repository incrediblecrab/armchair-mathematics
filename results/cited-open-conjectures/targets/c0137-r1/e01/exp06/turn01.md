```python
from functools import cache
from math import prod
import numpy as np
from sympy import Poly, ZZ, cyclotomic_poly, divisors, primerange, sieve, symbols

x = symbols("x")
A = cyclotomic_poly(1155, x, polys=True)
S = A + cyclotomic_poly(2310, x, polys=True)
E = Poly.from_list(A.all_coeffs()[::2], x, domain=ZZ)
assert S == 2 * E.compose(Poly(x**2, x))
print("degree E:", E.degree(), flush=True)

@cache
def phi_at_2(j):
    return ((1 << j) - 1) // prod(phi_at_2(d) for d in divisors(j)[:-1])

G = E
removed = []
B = 2 * E.degree()**2
for j, s in enumerate(sieve.totientrange(1, B + 1), 1):
    if s > G.degree() or j > 2*s*s or int(G.eval(2)) % phi_at_2(j):
        continue
    C = cyclotomic_poly(j, x, polys=True)
    e = 0
    while G.degree() >= s:
        Q, R = G.div(C, auto=False)
        if not R.is_zero:
            break
        G = Q
        e += 1
    if e:
        removed.append((j, e))
print("removed (index,multiplicity):", removed, "degree G:", G.degree(), flush=True)

unit, factors = G.factor_list()
assert unit == 1 and prod((f**e for f, e in factors), Poly(1, x)) == G
print("Q-factorization of G (degree,multiplicity):",
      [(f.degree(), e) for f, e in factors], flush=True)

if sum(e for f, e in factors) > 1:
    U = factors[0][0]
    V = G.exquo(U)
    print("k=1 split: stripped sum = 2 U(x^2)V(x^2)")
    print("U coefficients descending:", U.all_coeffs())
    print("V coefficients descending:", V.all_coeffs())
elif factors:
    # A simple root t mod p lifts to Q_p. If t is not an r-th power
    # mod p, the corresponding root of G is not an r-th power in Q_p
    # or in its embedded number field. Capelli then certifies G(x^r).
    pending = {2, 3, 5, 7, 11}
    coeff = list(map(int, G.all_coeffs()))
    derivative = G.diff()
    for p in primerange(3, 4000):
        relevant = sorted(r for r in pending if (p - 1) % r == 0)
        if not relevant:
            continue
        a = np.arange(1, p, dtype=np.int64)
        v = np.zeros_like(a)
        for c in coeff:
            v = (v * a + c % p) % p
        for t in map(int, a[v == 0]):
            d = int(derivative.eval(t)) % p
            if not d:
                continue
            for r in relevant:
                h = pow(t, (p - 1)//r, p)
                if r in pending and h != 1:
                    print("irreducibility witness (r,p,t,G'(t) mod p,t^((p-1)/r) mod p):",
                          (r, p, t, d, h), flush=True)
                    pending.remove(r)
        if not pending:
            break
    print("unresolved prime lifts:", sorted(pending))
else:
    print("G=1: all five stripped sums are 2")
```
