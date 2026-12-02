```python
from math import comb
from fractions import Fraction
import sympy as sp

# Check the local operator identity on an arbitrary function, not a test monomial.
x, y, a, b, q = sp.symbols("x y a b q")
F = sp.Function("F")(x, y)
A, L = a+b, a*x+b*y
def V(f):
    return a*(x*x-1)*sp.diff(f,x) + b*(y*y-1)*sp.diff(f,y)
def S(f):
    return L*f + V(f)

residual = S(S(F)) - q*q*F - ((L*L-q*q+V(L))*F + 2*L*V(F) + V(V(F)))
assert sp.expand(residual) == 0

# Lift L^2-q^2 into nonnegative products of degree-one X_i and
# degree-two B_ij=X_i*X_j-1. Derivatives of both types stay nonnegative
# in these generators, and V raises the formal degree by one.
massB = a*a*(x*x-1) + 2*a*b*(x*y-1) + b*b*(y*y-1)
assert sp.expand(A*A*(L*L-q*q) - ((A*A-q*q)*L*L + q*q*massB)) == 0
diag_multiplier = (L*L-q*q+V(L)).subs(y,x)
assert sp.expand(diag_multiplier - ((A*A-q*q)*x*x
                 + (q*q+a*a+b*b)*(x*x-1))) == 0
m = sp.symbols("m")
C = (2*m+1)**2-q*q
assert sp.expand(4*(q*q+m*m+(m+1)**2)-2*C) == 6*q*q+2
print("Exact identities verified: the normalized diagonal multiplier gives",
      "1 + [2 + (6*q^2+2)/C]*u; derivative remainder is cone-positive.")

# Check the stronger coefficientwise bound directly from the Ehrhart definition,
# independently of differential operators. All r=3 heights are (a,b,k-a-b).
tested = 0
for m in range(4,33):
    p, r = 2*m, 3
    s, D = p*r, (p+1)*r
    K = s//2
    W = [[comb(m*a+(m+1)*b+p,p) for b in range(K+1)] for a in range(K+1)]
    counts = [sum(W[a][b]*W[b][k-a-b]*W[k-a-b][a]
                  for a in range(k+1) for b in range(k-a+1)) for k in range(K+1)]
    g = []
    for k in range(K+1):
        hk = sum((-1)**j*comb(D,j)*counts[k-j] for j in range(k+1))
        g.append(hk-sum(g[j]*comb(s-2*j,k-j) for j in range(k)))
    lo, den = [1], 1
    for _ in range(r):
        for q in range(1,p,2):
            c = (p+1)**2-q*q
            b = 4*(q*q+m*m+(m+1)**2)
            lo = [c*v+b*w for v,w in zip(lo+[0],[0]+lo)]
            den *= c
    assert g[0]*den == lo[0] == den
    assert all(g[j]*den >= lo[j] > den*comb(K,j)*2**j for j in range(1,K+1))
    tested += len(g)
    if m == 4:
        print("m=4,r=3: exact top lower bound",Fraction(lo[-1],den),"actual",g[-1])
print("All",tested,"coefficients for r=3, m=4..32 meet the stronger product bound.")
```
