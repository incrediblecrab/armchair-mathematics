```python
import sympy as s
from functools import cache
from fractions import Fraction
from math import prod

q, m, p, u, v, x = s.symbols("q m p u v x")

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return s.Integer(0)
    if k == 0:
        return s.Integer(1)
    return s.expand(gaussian(n-1, k-1) + q**k * gaussian(n-1, k))

N = [s.expand(q**(4-j)*gaussian(4,j) -
              (q-m)*q**(3-j)*gaussian(3,j)) for j in range(4)]
f = {0: s.Integer(1)}
for mask in range(1, 16):
    J = [j for j in range(4) if (mask >> j) & 1]
    f[mask] = N[J[0]] * prod(gaussian(4-a,b-a) for a,b in zip(J,J[1:]))

def beta(mask):
    return s.expand(sum((-1)**((mask ^ t).bit_count()) * f[t]
                        for t in range(16) if (mask & t) == t))

A, P, Q, R, C = map(beta, (15, 11, 14, 13, 10))
B = s.expand(P+Q+R)
for name, z in zip(("A","P","Q","R","B","C"), (A,P,Q,R,B,C)):
    print(name, "=", s.factor(z))
    zq = s.Poly(z.subs(m,p*q), q)
    print("  two highest powers:", zq.terms()[:2])

# If (q+c)B > 2A+(q+c)^2 C, then B^2 > 8AC by AM-GM.
# Nonnegative coefficients after this substitution cover every admissible slab.
def shifted(z):
    return s.Poly(z.subs({q:2+u+v, m:2+u}, simultaneous=True), u, v)

for c in (0,-1,1):
    g = s.expand((q+c)*B-2*A-(q+c)**2*C)
    cert = shifted(g)
    print("scale q%+d" % c, "gap =", s.factor(g),
          "constant =", cert.coeff_monomial(1),
          "negative terms =", [(ij,k) for ij,k in cert.terms() if k<0][:6])

# Independent check from Definitions 2.4, 2.8, 3.1. All upper-flat
# counts are constant on each starting rank, so matrix multiplication
# performs convolution on the rank-aggregated rows.
def kernel_check(qq, mm):
    sub = {q:qq,m:mm}
    Z = s.eye(6)
    for i in range(5):
        for j in range(i+1,6):
            Z[i,j] = (1 if j == 5 else N[j-1].subs(sub)) if i == 0 else gaussian(5-i,j-i).subs(q,qq)
    mu = Z.inv()
    revchi = mu.applyfunc(s.sympify)
    for i in range(6):
        for j in range(i,6):
            revchi[i,j] = mu[i,j]*x**(j-i)
    revchi = revchi*Z
    K = s.zeros(6)
    for i in range(5):
        for j in range(i+1,6):
            K[i,j] = (-1)**(j-i)*s.exquo(revchi[i,j],x-1,x)
    h = [s.Integer(0)]*5+[s.Integer(1)]
    for i in range(4,-1,-1):
        h[i] = s.expand(sum(K[i,j]*h[j] for j in range(i+1,6)))
    a,b,c = (z.subs(sub) for z in (A,B,C))
    assert s.expand(h[0]-a*(1+x)**4-b*x*(1+x)**2-c*x**2) == 0
    print("kernel", (qq,mm), "gamma", (a,b,c), "H* ascending",
          list(reversed(s.Poly(h[0],x).all_coeffs())), "discriminant", b*b-4*a*c)

for pair in ((2,2),(3,2),(4,2),(5,5)):
    kernel_check(*pair)

abc = s.lambdify((q,m), (A,B,C), "math")
for qq in (4,8,16,32,64,128,256,512):
    def ratio(mm):
        a,b,c = abc(qq,mm)
        return Fraction(b*b,a*c)
    best = min(range(2,qq+1), key=ratio)
    print("finite optimum", qq, best, ratio(best))
```
