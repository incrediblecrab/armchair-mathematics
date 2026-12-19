```python
from math import comb, factorial, prod
import numpy as np
import sympy as sp

def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

# Exact Buryak expansion, including determinant cancellation and Gaussian
# moments, through genus 2 at three marks. Write A=D12, B=D13, C=D23.
a = sp.symbols("a1:4")
x = sp.symbols("x1:4")
def AX(f):
    return sp.Poly(f, *(a + x), domain=sp.QQ)
def X(f):
    return sp.Poly(f, *x, domain=sp.QQ)
def det(i, j):
    return AX(a[i]*x[j] - a[j]*x[i])
def c(r):
    return sp.Rational(1, 4**r * factorial(2*r+1))

A, B, C = det(0, 1), det(0, 2), det(1, 2)
S = X(sum(x))
moments = []
for R in range(3):
    num = AX(0)
    for r in range(R+1):
        s = R-r
        num += c(r)*c(s)*(
            AX(x[1])*A**(2*r)*(B+C)**(2*s+1)
            - AX(x[2])*B**(2*r)*(A-C)**(2*s+1))
    P = num.exquo(C)
    scale = 5**(R//2)
    assert all((scale*q).q % 5 for q in P.coeffs())
    out = {}
    for ex, q in P.terms():
        if any(d % 2 for d in ex[:3]):
            continue
        key = tuple(ex[3+i] + ex[i]//2 for i in range(3))
        wick = prod(prod(range(1, d, 2)) for d in ex[:3])
        out[key] = out.get(key, 0) + (-1)**R*q*wick
    moments.append(sp.Poly.from_dict(out, x, domain=sp.QQ))
for g in range(3):
    F = sum((moments[r]*S**(3*(g-r)) /
             sp.Integer(24**(g-r)*factorial(g-r))
             for r in range(g+1)), X(0))
    F = X(F.as_expr()).exquo(S)
    print("Buryak n=3, g=", g, " coefficient of x1^g x2^g x3^g:",
          F.coeff_monomial((g,g,g)))

# Independent one- and two-mark convention checks at g=2.
u, v = x[:2]
s = u+v
F2 = sp.cancel(sum((-1)**r*(u*v*s)**r*s**(3*(2-r)) /
                   sp.Integer(8**r*factorial(r)*(2*r+1)*
                              24**(2-r)*factorial(2-r))
                   for r in range(3))/s)
print("Buryak g=2, <tau4>, <tau2 tau3>:",
      sp.Rational(1, 24**2*factorial(2)),
      sp.Poly(F2,u,v).coeff_monomial((2,3)))

def budget(g, p):
    # Max factorial cost; break ties by fewest nonconstant zeta factors.
    z = [(0, 0)]
    for R in range(1, g+1):
        z.append(max((z[R-r][0]+vp(factorial(2*r+1),p), z[R-r][1]-1)
                     for r in range(1,R+1)))
    cost, neg_length = max((z[g-k][0]+vp(factorial(k),p), z[g-k][1])
                           for k in range(g+1))
    return cost, -neg_length

# Independent coefficient check using Liu-Xu Prop. 2.4.
# m ordinary marks at 1, one distinguished mark at t. Compute the full
# polynomial K=12^g (2g+m)! (m+t)^2 F, not evaluations at sample t's.
def fixed_profiles(G, p, M):
    E = 2*G//(p-1)
    L = 12**G * factorial(2*G+M)
    w = vp(L,p)
    assert w >= E and M % p == 0
    loss = p**(w-E)
    mod = p*loss
    D = 3*G+M
    K = np.zeros((M+1,G+1,D+1), dtype=np.int64)
    ones = [[0]*(G+1) for _ in range(M+2)]
    choose = [[comb(i,j) % mod for j in range(i+1)]
              for i in range(2*G+M+1)]

    def mulS(y,m,k):
        out = m**k*y
        for i in range(1,k+1):
            out[i:] += comb(k,i)*m**(k-i)*y[:-i]
        return out

    for m in range(M+1):
        for g in range(G+1):
            N = 2*g+m-1
            if N == -1:
                K[m,g,0] = 1
            else:
                split = np.zeros(D+1, dtype=np.int64)
                for j in range(m):
                    b = choose[m][j]
                    for h in range(g+1):
                        z = b*choose[N][2*h+j]*ones[m-j][g-h] % mod
                        if z:
                            split += z*K[j,h]
                ans = mulS(split % mod,m,1)
                if g:
                    ans += N*mulS(K[m,g-1],m,3)
                K[m,g] = ans % mod
            ones[m+1][g] = int(K[m,g].sum()) % mod

    raw = K[M,G]
    assert np.all(raw % loss == 0), "scaled specialized numerator not integral"
    scaled = raw//loss * pow((L//p**w) % p,-1,p) % p
    assert not scaled[:2].any()  # (M+t)^2 = t^2 mod p
    nz = [(d,int(q)) for d,q in enumerate(scaled[2:]) if q]
    print("pair", (G,p), "ordinary marks", M, "K modulus", mod,
          "nonzero coefficients (distinguished exponent, residue):", nz)
    # Once coefficientwise integrality is established by Buryak, rotation
    # of M=p^j marks kills every nonfixed orbit mod p.
    print("fixed profiles (repeated exponent, distinguished exponent, residue):",
          [((D-2-d)//M,d,q) for d,q in nz if (D-2-d) % M == 0])
    assert all((D-2-d) % M == 0 for d,q in nz)

for g,p in [(55,11),(50,5)]:
    print("pair", (g,p), "max Buryak factorial cost, least zeta count at max:",
          budget(g,p), flush=True)
for g,p,m in [(55,11,11),(50,5,5),(50,5,25)]:
    fixed_profiles(g,p,m)
```
