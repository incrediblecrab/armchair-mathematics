```python
from fractions import Fraction
from itertools import product
from math import gcd, prod
import sympy as s

# Specialize the same four-edge family to one rational parameter for all p >= 7.
x = Fraction(-4)
d = 14/x
b = -x*(x*x + 7*x + 14)/(x*x - 14)
c = (1+x, 1+b, 1-b*d/x, 1+d, 1, 1, 1)
w = [Fraction(1)]
for ci in c[:6]:
    w.append(1/(ci*w[-1]))
h = 1/(c[-1]*w[0]*w[-1])
inc = w + [h*a if j % 2 == 0 else a/h for j, a in enumerate(w)]
scaled = [a*(5 if j % 2 == 0 else 3) for j, a in enumerate(inc)]
assert all(a.denominator == 1 for a in scaled)
u, v = list(map(int, scaled[::2])), list(map(int, scaled[1::2]))
print("x=-4 weights:", tuple(map(str, c)))
print("integer u and v:", u, v)

# Check the integer word directly in (1), so reduction modulo any prime
# preserves each adjacency and both closing equalities.
L = [[0]*11]
R = [[0]*11]
def rhs(l, r, i):
    return r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]

for a, b in zip(u, v):
    r = R[-1]
    l = [L[-1][0]+a] + [0]*10
    for i in range(2, 11):
        l[i] = rhs(l, r, i) - r[i]
        if i == 2:
            l[1] = l[2]
    r = [r[0]+b] + [0]*10
    for i in range(2, 11):
        r[i] = rhs(l, r, i) - l[i]
    L.append(l)
    R.append(r)
assert L[-1] == R[-1] == [0]*11
edges = [(L[i], R[i]) for i in range(7)] + [(L[i+1], R[i]) for i in range(7)]
residuals = [l[i]+r[i]-rhs(l,r,i) for l,r in edges for i in range(2,11)]
assert all(l[1] == l[2] and r[1] == 0 for l,r in edges)
print("Equation (1) integer edge residuals:", len(residuals), "checked; values", set(residuals))
print("closed left/right colors:", [l[0] for l in L], [r[0] for r in R])
print("primes killing any increment:", sorted(s.factorint(abs(prod(u+v)))))

# Count valid x for every extension degree of the two remaining odd primes.
X = s.symbols('X')
J = X*(X+1)*(X+14)*(X**2-14)*(X**3+6*X**2+14*X+14)*(X**3+14*X**2+84*X+196)
print("J(-4) =", J.subs(X,-4))
for p in (3, 5):
    j = s.Poly(J, X, modulus=p)
    factors = j.factor_list()[1]
    degrees = [f.degree() for f, m in factors]
    print(f"p={p}: distinct irreducible factor degrees", sorted(degrees),
          "; excluded in degrees 1 through 6:", [sum(d for d in degrees if e % d == 0) for e in range(1,7)])
    for e in (2, 3):
        for a in product(range(p), repeat=e):
            f = s.Poly(X**e + sum(vv*X**i for i,vv in enumerate(a)), X, modulus=p)
            if f.is_irreducible and gcd(f.degree(), 0) == e and j.rem(f):
                print(f"q={p**e}: explicit valid x = residue of X modulo", f.as_expr(),
                      "; J(x) =", j.rem(f).as_expr())
                break
```
