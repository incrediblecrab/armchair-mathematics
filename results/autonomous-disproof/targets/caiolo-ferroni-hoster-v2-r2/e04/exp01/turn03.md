```python
import sympy as s
from functools import cache
from itertools import combinations

q, m, u = s.symbols("q m u")

@cache
def gb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return s.expand(gb(n-1, k-1) + q**k * gb(n-1, k))

def flag(J):
    if not J:
        return 1
    dims = [j-1 for j in J]
    k = dims[0]
    N = q**(4-k)*gb(4,k) - (q-m)*q**(3-k)*gb(3,k)
    return N * s.prod(gb(4-i,j-i) for i,j in zip(dims,dims[1:]))

def beta(J):
    return s.expand(sum((-1)**(len(J)-h)*flag(I) for h in range(len(J)+1)
                        for I in combinations(J,h)))

a = beta((1,2,3,4))
b = sum(beta(J) for J in ((2,3,4),(1,3,4),(1,2,4)))
c = beta((2,4))

# A positive margin P proves qb > 2a + q²c >= sqrt(8q²ac).
# This would certify both the sharp collision bound and the separator.
P = s.expand(q*b - 2*a - q**2*c)
P0, P1 = P.subs(m,2), s.diff(P,m)
assert s.expand(P-P0-(m-2)*P1) == 0
assert s.expand(q**2*(b*b-8*a*c) - (2*a-q**2*c)**2
                - P*(q*b+2*a+q**2*c)) == 0
assert s.expand(-4*(a-q*b/2+q**2*c/4) - (q**2*c+2*P)) == 0

for name, f in (("P(q,2)",P0), ("slope of P in m",P1)):
    print(name, "=", s.factor(f))
    print("ascending coefficients at q=2+u:",
          s.Poly(f.subs(q,2+u),u).all_coeffs()[::-1])
    print("factorization after shifting:", s.factor(f.subs(q,2+u)))

for Q in (2,3,5,7,11):
    rows = []
    for M in range(2,Q+1):
        A,B,C = (z.subs({q:Q,m:M}) for z in (a,b,c))
        rows.append((s.Rational(B*B,4*A*C),M,(A,B,C)))
    print("q, exact minimum (R, m, gamma):",Q,min(rows))
```
