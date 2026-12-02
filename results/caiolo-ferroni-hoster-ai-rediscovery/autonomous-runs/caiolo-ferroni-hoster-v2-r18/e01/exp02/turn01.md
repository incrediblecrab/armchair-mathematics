```python
import sympy as s
from math import comb

p, N, u = s.symbols("p N u")
rank = lambda t: t[1] + (t[0] == "P")
types = sorted([("T", i) for i in range(6)] + [("P", i) for i in range(1, 5)]
               + [("C", 5), ("E", 6)], key=rank)
r = list(map(rank, types))
m = len(types)

# Number of lower flats of type a in one upper flat of type b.
# C is a merged six-point hyperplane; E is the whole ground set.
def below(a, b):
    A, i = a
    B, j = b
    if a == b:
        return 1
    if B == "E":
        if A == "T":
            return comb(6, i)*p**i - (6*N if i == 5 else 0)
        return N if A == "C" else comb(6, i)
    if A == "T" and B == "C" and i <= 4:
        return comb(6, i)
    if i <= j:
        if A == B and A in ("T", "P"):
            return comb(j, i)
        if A == "T" and B == "P":
            return comb(j, i)*p**i
    return 0

Z = [[below(a, b) for b in types] for a in types]
M = [[0]*m for _ in types]
for i in range(m):
    M[i][i] = 1
    for j in range(i+1, m):
        M[i][j] = -s.expand(sum(M[i][l]*Z[l][j] for l in range(i, j)))

# chi^rev = mu^rev * zeta. Compute the bottom row of -bar(K)^(-1)
# for K = (chi^rev)^sgn, directly at three exact arguments.
def dual(x):
    x = s.Integer(x)
    h = [1]
    for j in range(1, m):
        total = 0
        for i in range(j):
            rev = sum(M[i][l]*x**(r[l]-r[i])*Z[l][j] for l in range(i, j+1))
            total += h[i]*(-1)**(r[j]-r[i])*rev/(x-1)
        h.append(s.expand(total))
    return h[-1]

xs = [0, -2, 2]
basis = s.Matrix([[(1+x)**5, x*(1+x)**3, x*x*(1+x)] for x in xs])
A, B, C = map(s.expand, basis.inv()*s.Matrix([dual(x) for x in xs]))
print("gamma coefficients:", (A, B, C))
print("loss per merger:", tuple(-v.diff(N) for v in (A, B, C)))
assert s.expand(dual(3) - (4**5*A + 3*4**3*B + 9*4*C)) == 0

D = s.expand(B**2 - 4*A*C)
print("quadratic coefficient in N:", D.coeff(N, 2))
at_max = lambda f: s.expand(f.subs(N, p**5))
shift = lambda f: s.Poly(f.subs(p, u+2), u).all_coeffs()
print("coefficients in u=p-2, descending:")
print("  -D'(p^5):", shift(at_max(-D.diff(N))))
print("  D(p^5):", shift(at_max(D)))
print("  gamma coefficients at N=p^5:", [shift(at_max(v)) for v in (A, B, C)])
print("  -64 G(-1/8) at N=p^5:", shift(at_max(-64*A + 8*B - C)))

for q in (2, 3, 5, 7, 11, 101):
    d = D.subs(p, q)
    kstar = -d.coeff(N, 1)/(2*d.coeff(N, 2)*q**4)
    ks = {max(0, min(q, int(t))) for t in (s.floor(kstar), s.ceiling(kstar))}
    val, k = min((d.subs(N, j*q**4), j) for j in ks)
    print("p, minimizing k, gamma, discriminant:", q, k,
          tuple(v.subs({p:q, N:k*q**4}) for v in (A, B, C)), val)
```
