```python
import sympy as s

a, r, k, b, z, y = s.symbols("a r k b z y")
# q=a+1; r=a-k is the residual degree of v.
N = [1, a, 1, a-r, 1, r-1]
Q = s.Matrix([
    [0, a,   0, 0,     1, 0],
    [1, a-1, 0, 0,     0, 0],
    [0, 0,   0, 0,     1, r-1],
    [0, 0,   0, a-r-1, 1, r-1],
    [1, 0,   1, a-r,   0, r-1],
    [0, 0,   1, a-r,   1, r-2],
])
d = list(Q * s.ones(6, 1))
assert s.diag(*N)*Q == (s.diag(*N)*Q).T
assert d == [a+1, a, r, a-1, a+1, a]

# Each edge weight is >= 2/(d_i+d_j) >= (4a-d_i-d_j)/(2a^2).
# The bridge makes the second inequality strict.
B = sum(N[i]*Q[i,j]*(4*a-d[i]-d[j]) for i in range(6)
        for j in range(6))/(4*a**2)
sep = a+1-k/a
margin = s.factor((2*a**2*(B.subs(r,a-k)-sep)))
assert s.expand(margin - ((k-1)*(k+2) + 2*k*(a-k-1))) == 0
print("R strictly exceeds tangent edge sum:", s.factor(B.subs(r,a-k)))
print("2a^2 times (tangent sum - separator):", "(k-1)(k+2)+2k(a-k-1)")

# Delete the left port: K_a and the connected right lobe H.
# Interlacing gives a-1 <= lambda2 <= rho(H), since H contains K_a.
mH = a*(a+1)/2 - k
hong = s.expand(2*mH-(a+1)+1)
print("Hong upper bound on rho(H)^2:", hong)
print("(separator-1)^2 minus Hong bound:", s.factor((sep-1)**2-hong))

# Exact limiting equation when r/a -> b; z=lambda2-(a-1).
chi = Q.charpoly(y).as_expr()
assert s.expand(chi.subs(r,1) - (y+1)*Q[:5,:5].subs(r,1).charpoly(y).as_expr()) == 0
P = s.Poly(chi.subs({r:a*b, y:a-1+z}), a)
print("shifted quotient polynomial: degree in a =", P.degree(),
      "; leading coefficient =", s.factor(P.LC()))
assert s.expand(P.LC()-(z-1)*(z-b**2)) == 0

# Exact limit of 2(q-R). Edges not touching v have degree differences <=2,
# hence total squared inverse-square-root difference O(1/a).
v_energy = ((r-1)*(1/s.sqrt(r)-1/s.sqrt(a))**2
            + (1/s.sqrt(r)-1/s.sqrt(a+1))**2)
u, beta = s.symbols("u beta", positive=True)
E = s.simplify(s.limit(v_energy.subs({a:u,r:u*beta}), u, s.oo))
print("limiting 2(q-R), 0<b<1:", s.factor(E))
print("limiting gap, b=1/2:", s.simplify((1-beta**2-E/2).subs(beta,s.Rational(1,2))))
```
