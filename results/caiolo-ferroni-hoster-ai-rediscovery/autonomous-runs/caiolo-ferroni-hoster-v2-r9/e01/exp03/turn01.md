```python
from functools import cache
import sympy as s
from sympy.polys.rings import ring

R, q, x = ring("q,x", s.ZZ)
Q, X = s.symbols("q x")

@cache
def G(k, h):
    if not 0 <= h <= k:
        return R.zero
    if h == 0 or h == k:
        return R.one
    return G(k-1, h-1) + q**h * G(k-1, h)

def rank(t):
    return t[1] + int(t[0] == "N")

def below(a, b, n):
    # Number of flats of type a below one fixed flat of type b.
    A, h, i = a
    B, k, j = b
    if B == "N":  # fixed U + p_label: rational subflats lie in U
        return G(k, h) if A == "N" or i == 0 else R.zero
    if A == "N":  # U + p_label is below rational W iff U and L are below W
        return n*q**(2*h)*G(k-2, h) if j == 2 else R.zero
    if not (i <= j and 0 <= h-i <= k-j):
        return R.zero
    return G(j, i)*G(k-j, h-i)*q**((j-i)*(h-i))

def dual(n):
    types = [("R", k, j) for k in range(7) for j in range(3)
             if 0 <= k-j <= 4]
    if n:
        types += [("N", h, 0) for h in range(5)]
    types.sort(key=rank)
    r = list(map(rank, types))
    m = len(r)
    Z = [[below(a, b, n) for b in types] for a in types]
    assert all(Z[i][j] == int(i == j) for i in range(m) for j in range(i+1))
    M = [[R.zero]*m for _ in range(m)]
    for i in range(m):
        M[i][i] = R.one
        for j in range(i+1, m):
            M[i][j] = -sum(M[i][k]*Z[k][j] for k in range(i, j))

    # chi^rev = mu^rev * zeta. Off diagonal, mu*zeta = 0 lets us
    # divide by x-1 by replacing each x^d with (x^d-1)/(x-1).
    S = [sum((x**t for t in range(d)), R.zero) for d in range(7)]
    H = [R.one]
    for j in range(1, m):
        v = R.zero
        for i in range(j):
            reduced = (-1)**(r[j]-r[i]) * sum(
                M[i][k]*Z[k][j]*S[r[k]-r[i]] for k in range(i+1, j+1))
            v += H[i]*reduced
        H.append(v)
    p = s.Poly(H[-1].as_expr(), X)
    coeff = [p.nth(i) for i in range(6)]
    assert p.degree() == 5 and coeff == coeff[::-1]
    return s.Matrix(coeff[:3])

base = dual(0)
step = (dual(1)-base).applyfunc(s.expand)
assert (dual(2)-base-2*step).applyfunc(s.expand) == s.zeros(3, 1)

def gamma(v):
    a, b, c = v
    return s.Matrix([a, b-5*a, c-3*b+5*a]).applyfunc(s.expand)

A, B = gamma(base), gamma(step)
D = [A[1]**2-4*A[0]*A[2],
     2*A[1]*B[1]-4*(A[0]*B[2]+B[0]*A[2]),
     B[1]**2-4*B[0]*B[2]]

def certificate(label, f):
    p = s.Poly(f, Q)
    if p.is_zero:
        print(label, "= 0")
        return
    v = min(k for (k,) in p.as_dict())
    g = p.exquo(s.Poly(Q**v, Q))
    coeff = g.all_coeffs()[::-1]
    shifted = g.shift(2).all_coeffs()
    print(label, "q-power", v, "remaining coefficients (ascending)", coeff,
          "min coefficient after q=2+u:", min(shifted))

for tag, vec in [("gamma(base)", A), ("gamma(step)", B), ("D in n", D)]:
    for i, f in enumerate(vec):
        certificate(f"{tag}[{i}]", f)

for q0 in [2, 3, 4, 8, 32]:
    ev = lambda v: [int(f.subs(Q, q0)) for f in v]
    print("q =", q0, "abc(base) =", ev(base), "abc(step) =", ev(step),
          "D (constant, linear, quadratic) =", ev(D))
```
