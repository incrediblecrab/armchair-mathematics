```python
import itertools
import math
import sympy as s

A, B, C, D, x, z = s.symbols("A B C D x z")
weights = (1+A, 1+B, 1+C, 1+D, 1, 1, 1)
mu = []
for j in range(4):
    matchings = [I for I in itertools.combinations(range(7), j)
                 if all((i+1) % 7 not in I for i in I)]
    mu.append(s.expand(sum(math.prod(weights[i] for i in I) for I in matchings)))
Q = sum(mu[j]*z**(7-2*j) for j in range(4))
S, T = A+B+C+D, A*C+B*D+A*D
expected = (z**7 + 7*z**5 + 14*z**3 + 7*z
            + S*(z**5+4*z**3+3*z) + T*(z**3+2*z) - A*D*z)
assert s.expand(Q-expected) == 0
print("Matching coefficients (mu1,mu2,mu3):", mu[1:])

b = -x*(x**2+7*x+14)/(x**2-14)
d = 14/x
sub = {A:x, B:b, C:-b*d/x, D:d}
assert all(s.cancel(f.subs(sub)) == 0 for f in mu[1:])
print("Four modified weights:", [s.factor(w.subs(sub)) for w in weights[:4]])
J = x*(x+1)*(x+14)*(x**2-14)*(x**3+6*x**2+14*x+14)*(x**3+14*x**2+84*x+196)
print("J degree and next coefficient:", s.degree(J,x), s.expand(J).coeff(x,10))

# gcd(J, X^q-X) over F_p counts distinct forbidden parameters in F_q,
# including extension fields. Reduce at each squaring rather than expanding X^q.
def forbidden(p, q):
    j = s.Poly(J, x, modulus=p)
    X = s.Poly(x, x, modulus=p)
    a, r, e = X, X**0, q
    while e:
        if e & 1:
            r = (r*a) % j
        a = (a*a) % j
        e //= 2
    return j.gcd(r-X)

for p, e in [(5,1),(3,2),(11,1),(13,1),(17,1),(19,1),(23,1),(5,2),
             (3,3),(31,1),(37,1),(41,1),(3,4),(101,1),(11,6),(13,6)]:
    q = p**e
    g = forbidden(p,q)
    info = ""
    if q <= 11:
        info += f"; forbidden-root polynomial={g.as_expr()}"
    if e == 1 and q <= 23:
        info += f"; valid x={[i for i in range(q) if g.eval(i) % p]}"
    print(f"q={q}: valid={q-g.degree()}, excluded={g.degree()}{info}")

# Test the whole four-consecutive-edge ansatz at q=5, including poles
# or solutions that might not appear in the rational parameterization.
sol5 = []
for vals in itertools.product(range(4), repeat=4):  # changes 0,1,2,3; 4 makes weight zero
    aa, bb, cc, dd = vals
    if ((aa+bb+cc+dd+7) % 5 == (aa*dd-14) % 5 == (aa*cc+bb*dd) % 5 == 0):
        sol5.append(vals)
print("q=5: all 4^4 admissible change tuples tested; solutions:", sol5)

# The exceptional characteristics can be tested as polynomial identities too.
print("char 2, changes (0,x,1+x,0):",
      [s.Poly(f.subs({A:0,B:x,C:1+x,D:0}), x, modulus=2).as_expr() for f in mu[1:]])
print("char 7, unchanged:", [int(f.subs({A:0,B:0,C:0,D:0})) % 7 for f in mu[1:]])
```
