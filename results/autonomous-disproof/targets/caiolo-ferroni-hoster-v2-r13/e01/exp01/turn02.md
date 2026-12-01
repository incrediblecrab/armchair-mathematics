```python
import sympy as sp
from functools import cache

q, x = sp.symbols("q x")
def P(a):
    return sp.Poly(a, q, x, domain=sp.ZZ)
zero, one, Q, X = map(P, (0, 1, q, x))

@cache
def G(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0:
        return one
    return G(n-1, k-1) + Q**k * G(n-1, k)

def identity():
    return [[one if i == j else zero for j in range(7)] for i in range(7)]

def inverse(U):
    V = identity()
    for i in reversed(range(6)):
        for j in range(i+1, 7):
            V[i][j] = -sum((U[i][k]*V[k][j] for k in range(i+1, j+1)), zero)
    return V

def from_definitions(t):
    # Rank-row sums of zeta in the original lattice. Above a nonempty
    # flat of rank i, the interval is the full subspace lattice of rank 6-i.
    Z = identity()
    for i in range(7):
        for j in range(i+1, 7):
            if i or j == 6:
                Z[i][j] = G(6-i, j-i)
            else:
                Z[i][j] = G(6,j) - t*G(5,j) + (t-one)*G(4,j)
    mu = inverse(Z)
    K = identity()
    for i in range(6):
        for j in range(i+1, 7):
            rev_chi = sum((mu[i][k]*Z[k][j]*X**(k-i) for k in range(i,j+1)), zero)
            K[i][j] = (-1)**(j-i+1) * rev_chi.exquo(X-one)
    H = inverse(K)[0][6]
    h = sp.Poly(H.as_expr(), x)
    a = h.nth(0)
    b = h.nth(1) - 5*a
    c = h.nth(2) - 10*a - 3*b
    assert H == P(a*(1+x)**5 + b*x*(1+x)**3 + c*x**2*(1+x))
    return a, b, c

for name, t in [("delete D", zero), ("delete q-1 hyperplanes", Q-one)]:
    a, b, c = from_definitions(t)
    # A common negative value of both endpoint quadratics suffices:
    # Gamma_t(-q/3) is affine in t.
    f = sp.Poly(3*q*b - 9*a - q**2*c, q, domain=sp.ZZ)
    print(name, ": -9 Gamma(-q/3) =", sp.factor(f.as_expr()))
    for shift in (1, 2):
        u = f.shift(shift)
        print("shift, degree, minimum coefficient, constant:",
              shift, u.degree(), min(u.all_coeffs()), u.nth(0))
    print("q=2 gamma:", [p.subs(q,2) for p in (a,b,c)])
```
