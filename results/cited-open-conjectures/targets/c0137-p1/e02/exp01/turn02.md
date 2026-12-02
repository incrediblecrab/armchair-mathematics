```python
import math
import sympy as s
from functools import reduce

x, y, Q = s.symbols("x y Q")
A = 1 + x + x**2
B = 1 - x + x**2 - x**3 + x**4
F = B*(y**4 + x*y**2 + x**2) + x**2*A*B.subs(x, y)

# F(x,x^q) = x^2 Phi_3(x) Phi_10(x) (Phi_(3p)(x)+Phi_(10q)(x)).
for q in (7, 79, 97, 139, 157):
    p = 2*q - 1
    S = s.cyclotomic_poly(3*p, x) + s.cyclotomic_poly(10*q, x)
    assert s.Poly(F.subs(y, x**q) - x**2*A*B*S, x).is_zero

# At a primitive k-th root, these are Galois conjugations for k odd,
# k = 2 mod 4, and k = 0 mod 4, respectively. Since q is odd, the
# same substitution acts on both x and y=x^q.
orders = set()
for label, u, v, accepts in [
    ("odd", x**2, y**2, lambda k: k % 2 == 1),
    ("2 mod 4", -x**2, -y**2, lambda k: k % 4 == 2),
    ("0 mod 4", -x, -y, lambda k: k % 4 == 0),
]:
    G = F.subs({x: u, y: v}, simultaneous=True)
    R = s.Poly(s.resultant(F, G, y), x, domain=s.ZZ)
    assert not R.is_zero
    _, fac = R.factor_list()
    cyclo, other = [], []
    for h, e in fac:
        if h.is_cyclotomic:
            d = h.degree()
            # k <= 2 phi(k)^2 follows prime-power by prime-power.
            k = next(k for k in range(1, 2*d*d + 1)
                     if s.totient(k) == d and s.cyclotomic_poly(k, x, polys=True) == h)
            cyclo.append((k, e))
            if accepts(k):
                orders.add(k)
        else:
            other.append(("x" if h.as_expr() == x else h.degree(), e))
    print("resultant", label, "degree", R.degree(), "cyclotomic (index,mult)", sorted(cyclo),
          "other (degree,mult)", other, flush=True)

print("all possible orders", sorted(orders), flush=True)
terms = s.Poly(F, x, y).terms()
exceptional = set()

def admissible(q):
    return q > 5 and s.isprime(q) and s.isprime(2*q-1)

for k in sorted(orders):
    C = s.cyclotomic_poly(k, x, polys=True)
    powers = [(s.Poly(x**a, x) % C).as_expr() for a in range(k)]
    den = int(k in (3, 10))
    generic = []
    for prime in s.factorint(k):
        for q in (prime, (prime+1)//2):
            if admissible(q):
                exceptional.add(q)

    for r in range(k):
        if (math.gcd(r, k) != 1 or math.gcd(2*r-1, k) != 1
                or (r-1) % math.gcd(k, 6)):
            continue
        # The j-th Euler derivative at a primitive k-th root is a
        # polynomial in Q for Q = r mod k. Its coefficient gcd detects
        # every exceptional integer Q where the generic multiplicity rises.
        for j in range(len(terms)):
            jet = sum(c*(a+b*Q)**j*powers[(a+b*r) % k] for (a, b), c in terms)
            jet = s.Poly(jet, x)
            if jet.is_zero:
                continue
            assert j >= den
            if j > den:
                generic.append((r, j-den))
            g = reduce(s.gcd, (s.Poly(c, Q, domain=s.QQ) for c in jet.coeffs()))
            for root in g.ground_roots():
                if root.is_Integer and int(root) % k == r and admissible(int(root)):
                    exceptional.add(int(root))
            break
        else:
            raise ArithmeticError(("no nonzero jet", k, r))
    print("order", k, "generic (q residue, multiplicity in S)", generic, flush=True)

for q in sorted(exceptional):
    p = 2*q-1
    S = s.cyclotomic_poly(3*p, x, polys=True) + s.cyclotomic_poly(10*q, x, polys=True)
    factors = []
    for k in sorted(orders):
        C = s.cyclotomic_poly(k, x, polys=True)
        while S.rem(C).is_zero:
            S = S.exquo(C)
            factors.append(k)
    print("exceptional parameter", q, "cyclotomic indices with multiplicity", factors)
print("finite exceptional parameter list", sorted(exceptional))
```
