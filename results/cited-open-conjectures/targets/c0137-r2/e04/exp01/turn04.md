```python
from math import comb
from fractions import Fraction
import sympy as s

x, t = s.symbols("x t")
X = s.Poly(t, t, domain=s.ZZ)
a, b = 2*X**0, X
for p in range(2, 242):
    a, b = b, X*b-a
    if p < 5 or not s.isprime(p):
        continue
    T = ((2*X+1)*b+X).exquo(X*(X+1))
    # Frobenius: modulo p the roots correspond bijectively to y^(p-1)=-1
    # by y=(t+1)/t. Then y^p=-y, so every factor has degree exactly two.
    F = T.set_modulus(p)
    assert F == ((X+1)**(p-1)+X**(p-1)).set_modulus(p)
    assert F.gcd(F.diff()).degree() == 0
    assert T.eval(s.Rational(-1,2)) == T.eval(2) == T.eval(-2) == 2
    if p <= 31:
        assert all(g.degree() == 2 and e == 1 for g,e in F.factor_list()[1])
print("Squarefree, all-quadratic reduction identity checked through 241.")

# A potential factorization contains a monic irreducible trace factor h
# of degree d. Its lift f is monic of degree 2d; B=S/f is squarefree.
# For gamma+gamma^-1=-1/2, T(-1/2)=2 and (2t+1)L_p=-t
# imply |f(gamma)|=2^-d, |B(gamma)|=2^(d+1).
# The cleared polynomial has squared coefficient norm 20 independently of p.
for p in (5, 7, 127):
    S = s.Poly(s.cyclotomic_poly(3*p,x)+s.cyclotomic_poly(4*p,x),x)
    cleared = S*s.Poly((x*x+x+1)*(x*x+1),x)
    target = s.Poly((2*x*x+x+2)*(x**(2*p)+1)+(x*x+1)*x**p,x)
    assert cleared == target and sum(v*v for v in target.all_coeffs()) == 20
print("Cleared squared norm 20; M(B) <= sqrt(20) < 8.")

# Check the confluent Vandermonde identity on a nonmonic test polynomial.
# The same identity is used for B of degree n at gamma with k confluent rows.
roots = [-3, 1, 4]
gamma = s.Rational(2,7)
k = 4
n = len(roots)
N = n+k
B = 2*s.prod(x-z for z in roots)
rows = [[z**i for i in range(N)] for z in roots]
rows += [[comb(i,j)*gamma**(i-j) if i>=j else 0 for i in range(N)] for j in range(k)]
assert s.Matrix(rows).det()**2 * 2**(2*(N-1)) == s.discriminant(B,x)*B.subs(x,gamma)**(2*k)
print("Confluent determinant normalization checked.")

# If 2^j <= p < 2^(j+1), choose k=2^ceil((j+2)/2), so n<=2p<=k^2.
# Hadamard on the determinant, M(B)<8 and |disc(B)|>=1 imply
# d+1 <= 3(n+k)/k + (n+k^2)/(2k)*log2(n+k) <= (j+7)*k.
# In the opposite direction, Dimitrov's house bound applied to an
# irreducible factor of f gives rho >= 2^(1/(8d)). For every exterior
# root of S, rho^p < 6p: use |2t+1|=2|x-gamma||x-conj(gamma)|/rho,
# max of the two distances >= sqrt(15)/4, and rho < 2.
# Hence d > 2^j/(8(j+4)). Check disjointness with integer arithmetic.
def gap(j):
    k = 1 << ((j+3)//2)
    return Fraction(1 << j, 8*(j+4)*(j+7)*k)

for j in (28,29,30,31,32,33):
    print("dyadic exponent", j, "lower/upper comparison", gap(j))
assert min(gap(30),gap(31)) > 1
# gap(j+2)/gap(j)=2*(j+4)*(j+7)/((j+6)*(j+9)), >1 for all j>=30
z = s.symbols("z", nonnegative=True)
print("two-step monotonicity numerator at j=30+z:",
      s.expand(2*(z+34)*(z+37)-(z+36)*(z+39)))
print("All p >= 2^30 excluded by these two bounds, using Dimitrov.")

# Stronger small-degree exclusion for the remaining p>=1601, with no
# floating point. At r>=2, the two distance factors give r^p<=5, impossible.
# For 1<r<2, r^p <= 1+4*r^2/(sqrt(15)*(r-1)), decreasing RHS in r.
# Use a rational r0 < 2^(1/(8d)) and 387/100 < sqrt(15).
def excludes(d,p):
    q = 10**7
    lo, hi = q, 2*q
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**(8*d)<2*q**(8*d):
            lo=mid
        else:
            hi=mid
    r=Fraction(lo,q)
    bound=1+400*r*r/(387*(r-1))
    return r**p>bound, r, bound

for d in (22,24,26):
    ok,r,bound=excludes(d,1601)
    print("trace degree", d, "excluded for all p>=1601:", ok, "r0:", r,
          "r0^1601 floor:", int(r**1601), "upper ceil:", -(-bound.numerator//bound.denominator))
```
