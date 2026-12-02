```python
import sympy as sp
from functools import cache

q, n = sp.symbols("q n")
def P(e):
    return sp.Poly(e, q, n, domain=sp.ZZ)
zero, one, Q, N = map(P, (0, 1, q, n))

@cache
def gaussian(j, i):
    if i == 0 or i == j:
        return one
    return gaussian(j-1, i-1) + Q**i * gaussian(j-1, i)

def rank(T):
    kind, j = T
    return 0 if kind == "empty" else j + 1 + (kind == "B")

types = [("empty", -1)] + sorted(
    [(kind, j) for j in range(5) for kind in ("A", "B")], key=rank)
r = list(map(rank, types))
m = len(types)

# Row T, column S aggregates all intervals [F,T] with F of type S.
# Under this convention incidence convolution becomes reversed matrix multiplication.
def count(T, S):
    if T == S or S[0] == "empty":
        return one
    t, j = T
    s, i = S
    if rank(S) >= rank(T) or i > j or (t == "A" and s == "B"):
        return zero
    k = j-i
    return gaussian(j, i) * (Q**(2*k) if s == "B" else
                              Q**k * (N if t == "B" else one))

Z = [[count(T, S) for S in types] for T in types]
mu = [[zero]*m for _ in types]
for i in range(m):
    mu[i][i] = one
    for j in range(i):
        mu[i][j] = -sum((Z[i][k]*mu[k][j] for k in range(j, i)), zero)

# chi^rev = mu^rev * zeta, so its aggregated matrix is Z @ mu^rev.
# Form the signed reduced kernel and solve bar(kernel) @ H = -I at column empty.
H = [[one]]
for i in range(1, m):
    h = [zero]*r[i]
    for j in range(i):
        if Z[i][j] == zero:
            continue
        d = r[i]-r[j]
        p = [zero]*(d+1)
        for k in range(j, i+1):
            p[r[k]-r[j]] += (-1)**d * Z[i][k]*mu[k][j]
        assert sum(p, zero) == zero
        w = zero
        for t in range(d):
            w -= p[t]  # coefficient of x^t after exact division by x-1
            for u, v in enumerate(H[j]):
                h[t+u] += w*v
    H.append(h)

assert types[-1] == ("B", 4)
h = H[-1]
assert h == h[::-1]
a = h[0]
b = h[1]-5*a
c = h[2]-10*a-3*b
assert all(f.degree(n) == 1 for f in (a, b, c))
print("Independent incidence calculation, gamma at (2,2):",
      [int(f.eval(n, 2).eval(2)) for f in (a, b, c)])

D = b*b-4*a*c
K = D.eval(n, 2)
L = D.diff(n).eval(n, 2)
J = D.diff(n).diff(n).eval(n, 2).exquo_ground(2)
assert D.degree(n) == 2
R = 4*J*K-L*L  # 4 J D = (2 J (n-2) + L)^2 + R

for name, f in (("J", J), ("R", R)):
    u = next((v for v in range(2, 101) if min(f.shift(v).all_coeffs()) >= 0), None)
    print(name, "degree", f.degree(), "first nonnegative shift >=2:", u,
          "value at 2", f.eval(2), "leading coeff", f.LC())
    if u is not None:
        coeff = f.shift(u).all_coeffs()
        print("  shift:", u, "minimum coefficient:", min(coeff),
              "constant:", coeff[-1], "coefficient sum:", sum(coeff))
    content, factors = sp.factor_list(f)
    print("  factorization content:", content)
    for g, e in factors:
        print("  factor exponent, degree, minimum coeff after shift by 2:",
              e, g.degree(), min(g.shift(2).all_coeffs()),
              "factor:", g.as_expr() if g.degree() <= 16 else "(omitted)")

for p in (2, 3, 5, 7, 11, 13, 17, 31, 101):
    k, l, j = [int(f.eval(p)) for f in (K, L, J)]
    choices = {0, p-2}
    if j > 0 and 0 < -l < 2*j*(p-2):
        t = -l//(2*j)
        choices.update((t, t+1))
    value, arg = min((k+l*t+j*t*t, t+2) for t in choices)
    print("q, minimizing n, D:", p, arg, value)
```
