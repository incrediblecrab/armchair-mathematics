```python
from functools import cache
from itertools import combinations
from math import comb, factorial
from fractions import Fraction
import sympy as s

q = s.Symbol("q")
Q = s.Poly(q, q, domain=s.ZZ)
one, zero = Q**0, 0*Q

@cache
def gaussian(n, a):
    if not 0 <= a <= n:
        return zero
    if a == 0 or a == n:
        return one
    return gaussian(n-1, a-1) + Q**a * gaussian(n-1, a)

@cache
def local(n, j, T):
    # Flags of ranks T in the product of a subspace lattice and a Boolean lattice.
    if not T:
        return one
    m = T[-1]
    return sum((gaussian(n, m-i) * comb(j, i) * local(m-i, i, T[:-1])
                for i in range(max(0, m-n), min(j, m)+1)), zero)

@cache
def inside(k, T):
    if not T:
        return one
    m = T[-1]
    assert 1 <= m <= 3
    return sum((gaussian(4, m-j) * comb(k, j) * local(m-j, j, T[:-1])
                for j in range(m+1)), zero)

@cache
def flags(k, T):
    if not T:
        return one
    m = T[-1]
    total = inside(k, T[:-1]) if m == 4 else inside(k, T)
    for j in range(m):
        a = m-1-j
        total += gaussian(4, a) * comb(k, j) * Q**(4-a) * local(a+1, j, T[:-1])
    return total

def beta(k, T):
    return sum(((-1)**(len(T)-i) * flags(k, U)
                for i in range(len(T)+1) for U in combinations(T, i)), zero)

def gamma(k):
    return (beta(k, (1,2,3,4)),
            sum((beta(k, T) for T in [(2,3,4), (1,3,4), (1,2,4)]), zero),
            beta(k, (2,4)))

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

for i in range(5):
    for T in combinations(range(1,5), i):
        assert flags(0,T) == local(5,0,T)

gs = [gamma(k) for k in range(8)]
basis = [newton(list(col)) for col in zip(*gs)]
for label, coeffs in zip("ABC", basis):
    assert all(p.is_zero for p in coeffs[4:])
    print(label, "coefficients of binom(k,j), j=0..3:",
          [s.factor(p.as_expr()) for p in coeffs[:4]])

ds = [B*B-4*A*C for A,B,C in gs]
dc = newton(ds)
assert dc[7].is_zero
print("D=B^2-4AC in binom(k,j) and (q-2)^i:")
for j,p in enumerate(dc[:7]):
    coeff = list(reversed(p.shift(2).all_coeffs()))
    print("j, degree, constant, min nonzero, negative (i,value):",
          j, p.degree(), coeff[0], min(v for v in coeff if v),
          [(i,v) for i,v in enumerate(coeff) if v<0])

lam = s.Symbol("lambda", positive=True)
leaders = []
for coeffs in basis:
    d = max(int(p.degree())+3*j for j,p in enumerate(coeffs[:4]) if not p.is_zero)
    lead = sum(p.LC()*lam**j/factorial(j) for j,p in enumerate(coeffs[:4])
               if not p.is_zero and int(p.degree())+3*j == d)
    leaders.append(lead)
    print("crossover weighted degree and leading coefficient:", d, s.factor(lead))
a,b,c = leaders
R = s.factor(4*a*c/b**2)
print("limiting R, derivative, R(15/7):",
      R, s.factor(s.diff(R,lam)), s.factor(R.subs(lam,s.Rational(15,7))))

for z in [2,3,5,11]:
    k = 15*z**3//7
    A,B,C = [sum(comb(k,j)*int(p.eval(z)) for j,p in enumerate(col[:4]))
             for col in basis]
    print("(q,k), (A,B,C), D, R:", (z,k), (A,B,C), B*B-4*A*C,
          Fraction(4*A*C,B*B))
```
