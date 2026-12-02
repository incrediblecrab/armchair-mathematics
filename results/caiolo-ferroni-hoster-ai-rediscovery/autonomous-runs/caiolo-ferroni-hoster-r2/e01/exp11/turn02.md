```python
import sympy as s
from sympy.polys.rings import ring

R, q, n = ring("q,n", s.QQ)
zero, one = R.zero, R.one
T = sorted(((a,j) for a in range(4) for j in range(4)), key=sum)
r = list(map(sum, T))
L = len(T)

def extensions(A, B):
    a,j = A
    b,k = B
    if a > b or j > k:
        return zero
    m,h = 3-a,b-a
    gauss = one if h in (0,m) else sum((q**i for i in range(m)), zero)
    count = gauss*q**((3-b)*(k-j))
    if k < 3:
        for i in range(k-j):
            count *= (n-j-i)*s.QQ(1,i+1)
    return count

# Matrices acting on functions constant on each of the 16 flat types.
Z = [[extensions(A,B) for B in T] for A in T]
M = [[zero for B in T] for A in T]
for a in range(L):
    M[a][a] = one
    for b in range(a+1,L):
        M[a][b] = -sum((M[a][c]*Z[c][b] for c in range(a,b)),zero)

# Compute the top column of -bar(K)^(-1) modulo x^3.
# K = (mu^rev * zeta)^sgn; 1/(x-1) = -1-x-x^2 modulo x^3.
H = [[zero for i in range(3)] for A in T]
H[-1][0] = one
for a in reversed(range(L-1)):
    for b in range(a+1,L):
        if not Z[a][b]:
            continue
        K = [zero,zero,zero]
        for c in range(a,b+1):
            d = r[c]-r[a]
            if d <= 2:
                K[d] += (-1)**(r[b]-r[a])*M[a][c]*Z[c][b]
        for i in range(3):
            reduced = -sum(K[:i+1],zero)
            for j in range(3-i):
                H[a][i+j] += reduced*H[b][j]

h0,h1,h2 = H[0]
g0 = h0
g1 = h1-5*g0
g2 = h2-10*g0-3*g1
D = g1**2-4*g0*g2
Q,N = q.as_expr(),n.as_expr()
u,v = s.symbols("u v")
for a,b in [(5,4),(5,5),(11,11)]:
    at = {Q:a,N:b}
    print((a,b), "Gamma =", tuple(g.as_expr().subs(at) for g in (g0,g1,g2)),
          "Delta =", D.as_expr().subs(at))

# A fixed negative evaluation of Gamma would separate its two roots
# throughout the entire family, without needing the quartic in n.
gap = g1-g0-g2
e = min(i for i,j in gap)
gap_poly = s.cancel(2*gap.as_expr()/Q**e)
coeff = s.Poly(gap_poly.subs(N,4+v),v)
print("2*(-Gamma(-1))/q**%d, by increasing powers of n-4:" % e)
for j in range(coeff.degree()+1):
    p = s.Poly(coeff.nth(j), Q)
    print("j =", j, "p_j(q) =", s.factor(p.as_expr()))
    shifted = s.Poly(p.as_expr().subs(Q,5+u),u)
    print("degree, minimum coefficient, constant of p_j(5+u):",
          shifted.degree(),min(shifted.all_coeffs()),shifted.nth(0))

P = s.Poly(s.cancel(4*D.as_expr()/Q**6).subs({Q:5+u,N:4+v}),u,v)
print("Independent discriminant check:",
      len(P.terms()), P.coeff_monomial(1),
      [min(P.coeff_monomial(u**i*v**j) for i in range(19)) for j in range(5)])
```
