```python
from fractions import Fraction
from math import comb, factorial
import sympy as sp

def gamma(q, m, choose):
    n = q*m
    N4 = choose(n,4) - choose(q,4)*m**4
    S0 = q**4 - (q-m)
    S1, S2, S3 = (choose(q,j)*q**(4-j)*m**j for j in (1,2,3))
    return (S3-S2+S1-S0 + N4 - choose(n-1,3),
            4*S3-2*S1+3*S0 + 11*N4 - (4*choose(n,3)-2*n+3),
            S2-S0 + 5*N4 - (choose(n,2)-1))

q, p = sp.symbols("q p", positive=True)
def binpoly(n,k):
    return sp.prod(n-i for i in range(k))/factorial(k)

lead = [sp.Poly(f,q).LC().factor() for f in gamma(q,p*q,binpoly)]
a,b,c = lead
limit = b**2/(4*a*c)
print("leading vector:", lead)
print("R_limit(p) - 28/5:", sp.factor(limit-sp.Rational(28,5)))
print("limiting B/A, C/A:", [sp.cancel(f/a).subs(p,sp.Rational(8,9)) for f in (b,c)])

def newton(values):
    coeff = []
    while values:
        coeff.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    while coeff and coeff[-1] == 0:
        coeff.pop()
    return coeff

# Each residue ray uses q=q0+9k, m=floor(8q0/9)+8k. Composite
# sample arguments only evaluate the counting polynomials, not matroids.
for q0 in (7,8,10,11,13,14):
    rows = []
    for k in range(17):
        Q = q0 + 9*k
        M = 8*Q//9
        assert Q-3*(Q-M) >= 4
        A,B,C = gamma(Q,M,comb)
        rows.append((A,B,C,B-A-C,5*B*B-112*A*C,20*A*C))
    cols = list(map(newton,map(list,zip(*rows))))
    print("q0 =",q0,"degrees =", [len(v)-1 for v in cols],
          "min Newton coefficients of A,C,-G(-1),5B²-112AC =",
          [min(cols[i]) for i in (0,2,3,4)])
    J,D = cols[-2:]
    if len(J)+1 == len(D):
        print("  lim q*(R-28/5) =", Fraction(9*(len(D)-1)*J[-1],D[-1]))

for Q in (7,97,997,1000003):
    A,B,C = gamma(Q,8*Q//9,comb)
    R = Fraction(B*B,4*A*C)
    print("q =", Q, "floor(10^8 R) =", 10**8*R.numerator//R.denominator)
```
