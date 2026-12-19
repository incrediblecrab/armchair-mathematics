```python
from itertools import combinations
from math import gcd
import sympy as s

x, y, z = s.symbols("x y z")
phi = {n: int(s.totient(n)) for n in range(2, 61)}
bases = [(a, b) for a, b in combinations(phi, 2)
         if phi[a] == phi[b] <= 12 and gcd(a, b) == 1 and b != 2*a]

def signature(factors):
    return [(tuple(h.degree_list()), e) for h, e in factors]

def modular_witness(f, g):
    # A full-degree irreducible fiber certifies P: its Y-content is 1
    # because f and g are distinct, coprime, and monic.
    for ell in s.primerange(3, 50):
        for t in range(min(ell, 10)):
            h = (g.eval(t)*f + f.eval(t)*g).set_modulus(ell)
            if h.degree() == f.degree() and h.is_irreducible:
                return int(ell), t
    return None

print("eligible bases:", len(bases), flush=True)
splits = []
for a, b in bases:
    f, g = [s.Poly(s.cyclotomic_poly(n, x), x, domain=s.ZZ) for n in (a, b)]
    F, G = f.as_expr(), g.as_expr()
    P = s.Poly(G*F.subs(x, y) + F*G.subs(x, y), x, y, domain=s.ZZ)
    T = s.Poly(P.as_expr().subs(y, x*z**2), x, z, domain=s.ZZ)
    c, pf = P.factor_list()
    k, tf = T.factor_list()
    assert c*s.prod(h**e for h, e in pf) == P
    assert k*s.prod(h**e for h, e in tf) == T
    odd = next(i for i in range(f.degree()) if (f+g).nth(i) % 2)
    witness = modular_witness(f, g) if sum(e for _, e in pf) == 1 else None
    print((a, b), "P:", signature(pf), "P(X,XZ^2):", signature(tf),
          "fiber (prime,X):", witness, "odd coefficient index of f+g:", odd,
          flush=True)
    if sum(e for _, e in tf) > 1:
        primes = [int(p) for p in s.primerange(3, 600)
                  if (a*b) % p and b*p > 500][:2]
        splits.append((a, b, primes))
        print("pullback factors:", [(h.as_expr(), e) for h, e in tf], flush=True)

print("split bases and required specialization primes:", splits)
```
