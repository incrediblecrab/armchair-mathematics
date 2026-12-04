```python
import sympy as s
from itertools import combinations

# A fixed rational observation direction with trivial stabilizer in the
# symmetry group. Thus distinct symmetry copies separate linearly in R.
n = s.Matrix([40, 80, 1999]) / 2001
I = s.eye(3)
assert n.dot(n) == 1
def D4(i, j, k, l):
    a = (i, j, k, l)
    mixed = sum(I[a[p], a[q]] * s.prod(n[a[h]] for h in range(4) if h not in (p,q))
                for p,q in combinations(range(4), 2))
    return (105*s.prod(n[h] for h in a) - 15*mixed
            + 3*(I[i,j]*I[k,l] + I[i,k]*I[j,l] + I[i,l]*I[j,k]))

K = s.Matrix(3, 3, lambda i,j: D4(i,j,2,2))
t, y = s.symbols('t y', real=True)
c, v = (1-t**2)/(1+t**2), 2*t/(1+t**2)
Q = s.Matrix([[c,0,-v],[0,1,0],[v,0,c]])
# Reverse the spin of both packets: quadratic stress unchanged, cubic flips.
B = s.factor(s.trace(K*Q*s.diag(0,2,2)*Q.T))
G = s.factor(s.trace(K*Q*s.diag(0,-30,30)*Q.T))
lo, hi = s.S.Zero, s.Rational(1,2)
assert B.subs(t,lo) > 20 and B.subs(t,hi) < -15
# y/(2+2y) parametrizes [0,1/2); coefficient signs give an exact certificate.
certificate = s.factor((G-300).subs(t, y/(2+2*y)))
num, den = s.fraction(certificate)
assert min(s.Poly(num,y).all_coeffs()) > 0 and min(s.Poly(den,y).all_coeffs()) > 0
assert G.subs(t,hi) > 300
print("B(0), B(1/2):", B.subs(t,lo), B.subs(t,hi))
print("G(y/(2+2y))-300:", certificate)
```
