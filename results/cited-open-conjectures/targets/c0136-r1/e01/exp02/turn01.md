```python
from fractions import Fraction
from math import comb, factorial

G, M = 50, 35
C = 24**G * factorial(G) * factorial(3*G)

# Set s = hbar^2, y = t_2/240. Row k stores d_y^k at y=0.
# At genus h the x-degree is d+k-3h: d=1 for the background u,
# d=D for its variation v in t_D. Q stores rows of u^2.
U, Q = [[1]], []

def step(V, k, d, linear):
    # u_y = d_x(40u^3 + 20s*u*u'' + 10s*(u')^2 + s^2*u'''').
    # Use this flux for u, or its derivative in the direction v.
    alpha, beta = (120, 20) if linear else (40, 10)
    flux = [0] * (1 + min(G, (d+k+1)//3))
    for b, v in enumerate(V[k]):
        if b+2 < len(flux):
            j = d+k-3*b
            flux[b+2] += j*(j-1)*(j-2)*(j-3)*v
    for i in range(k+1):
        w, row = comb(k, i), V[k-i]
        for a, q in enumerate(Q[i]):
            c = alpha*w*q
            for b in range(min(len(row), len(flux)-a)):
                flux[a+b] += c*row[b]
        for a, u in enumerate(U[i]):
            ell, c = i+1-3*a, beta*w*u
            for b in range(min(len(row), len(flux)-a-1)):
                j = d+k-i-3*b
                flux[a+b+1] += c*(ell*(ell-1) + ell*j + j*(j-1))*row[b]
    return [(d+k+2-3*h)*f for h, f in enumerate(flux)]

for k in range(M):
    q = [0] * (1 + (k+2)//3)
    for i in range(k+1):
        w = comb(k, i)
        for a, u in enumerate(U[i]):
            for b, v in enumerate(U[k-i]):
                q[a+b] += w*u*v
    Q.append(q)
    U.append(step(U, k, 1, False))

A, exponents = [], []
for m in range(M+1):
    D = 3*G-m
    # Multiply the initial linear term by C to use only integer flow arithmetic.
    init = []
    for h in range(D//3+1):
        z, rem = divmod(C, 24**h * factorial(h) * factorial(D-3*h))
        assert rem == 0
        init.append(z)
    V = [init]
    for k in range(m):
        V.append(step(V, k, D, True))
    assert D+m-3*G == 0
    B = Fraction(V[m][G], C * 240**m)
    # B = <tau_0^2 tau_D tau_2^m>. Apply string twice, then dilaton.
    n = 2*G-2+m
    a = B
    if m >= 1:
        a -= m*(2*n+1)*A[m-1]
    if m >= 2:
        a -= m*(m-1)*(n-1)*(n+1)*A[m-2]
    assert a > 0
    A.append(a)
    den, e = a.denominator, 0
    while den % 5 == 0:
        den //= 5
        e += 1
    exponents.append(e)
    if e >= 26:
        print("counterexample: m, exponent, reduced A_m =", m, e, a)

assert A[0] == Fraction(1, 24**G * factorial(G))
# Independent tau_2 Virasoro equation at m=1.
assert 15*A[1] == 297*295*A[0] + Fraction(1, 2*24**49*factorial(49))
print("denominator exponents in order m=0,...,35:", exponents)
peak = max(exponents)
print("maximum:", peak)
for m, e in enumerate(exponents):
    if e == peak:
        a = A[m] * 5**e
        print("maximizer m, scaled residue mod 5:",
              m, a.numerator * pow(a.denominator, -1, 5) % 5)
```
