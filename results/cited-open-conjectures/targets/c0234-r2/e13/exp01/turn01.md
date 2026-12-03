```python
import sympy as S
from sympy import Matrix

a, t, z = S.symbols("a t z")
w, u = 1 + a, (1 + a)/a

def T(c):
    return Matrix([[z, c], [1, 0]])

def zero2(expr):
    num, den = S.cancel(expr).as_numer_denom()
    gens = sorted(num.free_symbols | den.free_symbols | {z}, key=str)
    assert not S.Poly(den, *gens, modulus=2).is_zero
    return S.Poly(num, *gens, modulus=2).is_zero

A = T(1)*T(a)*T(w)
symbolic_checks = {
    "tr(A)=z^3": A.trace() - z**3,
    "tr(A T(t))=z^4+t z^2+w+at": (A*T(t)).trace() - (z**4+t*z**2+w+a*t),
    "tr(T(u)^2)=z^2": (T(u)**2).trace() - z**2,
    "tr(T(u)^2 A)=z^5": (T(u)**2*A).trace() - z**5,
    "tr(T(1)^4)=z^4": (T(1)**4).trace() - z**4,
    "tr(A T(1)^4)=z^7": (A*T(1)**4).trace() - z**7,
}

X = Matrix(2, 2, S.symbols("x0:4"))
Y = Matrix(2, 2, S.symbols("y0:4"))
x, y, v = X.trace(), Y.trace(), (X*Y).trace()
symbolic_checks.update({
    "tr(X^2)=x^2": (X**2).trace() - x**2,
    "tr(Y^2)=y^2": (Y**2).trace() - y**2,
    "left child cross-trace defect=(x^2+det X)(v-xy)":
        (X**2*(X*Y)).trace() - x**3*y - (x**2+X.det())*(v-x*y),
    "right child cross-trace defect=(y^2+det Y)(v-xy)":
        ((X*Y)*Y**2).trace() - x*y**3 - (y**2+Y.det())*(v-x*y),
})
for name, residual in symbolic_checks.items():
    assert zero2(residual), name
    print("identity:", name)

# F4 polynomial basis: 2=omega, 3=1+omega, omega^2=1+omega.
def mul(x, y):
    p = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return p ^ (7 if p & 4 else 0)

def inv(x):
    assert x in (1, 2, 3)
    return mul(x, x)

# Independent polynomial-matrix product; coefficients in increasing z degree.
def trace_coeffs(word):
    width = len(word) + 1
    I = [1] + [0]*(width-1)
    O = [0]*width
    p, q, r, s = I, O, O, I
    def step(v, b, c):
        return ([x ^ y for x, y in zip([0]+v[:-1], b)], [mul(x, c) for x in v])
    for c in word:
        p, q = step(p, q, c)
        r, s = step(r, s, c)
    return [x ^ y for x, y in zip(p, s)]

def monomial(word):
    return trace_coeffs(word) == [0]*len(word) + [1]

A4 = (1, 2, 3)
pairs = [((2, 2), A4), (A4, (1, 1, 1, 1))]
certs = {}
for depth in range(5):
    endpoints = set()
    for Xw, Yw in pairs:
        assert len(Yw) == len(Xw)+1
        assert all(monomial(W) for W in (Xw, Yw, Xw+Yw))
        for W in (Xw, Yw):
            endpoints.add(len(W))
            certs.setdefault(len(W), W)
    assert endpoints == set(range(2 << depth, (4 << depth)+1))
    print("depth, pairs, complete interval:", depth, len(pairs), min(endpoints), max(endpoints))
    pairs = [child for Xw, Yw in pairs
             for child in ((Xw+Xw, Xw+Yw), (Xw+Yw, Yw+Yw))]

C = certs[43]
n = len(C)
W = [1]
for c in C[:-1]:
    W.append(inv(mul(c, W[-1])))
h = inv(mul(C[-1], mul(W[-1], W[0])))
increments = W + [mul(s, h if j % 2 == 0 else inv(h)) for j, s in enumerate(W)]
def digits(xs):
    return "".join(map(str, xs))
print("n, weight word, nonzero trace coefficients:", n, digits(C),
      [(i, s) for i, s in enumerate(trace_coeffs(C)) if s])
print("h, first half, second half:", h, digits(W), digits(increments[n:]))

def walk(k):
    O = (0,)*(k+1)
    L = R = O
    edges = []
    for j, d in enumerate(increments):
        assert d != 0
        edges.append((L, R))
        left = j % 2 == 0
        v = [0]*(k+1)
        v[0] = (L[0] if left else R[0]) ^ d
        l, r = (v, R) if left else (L, v)
        for i in range(2, k+1):
            rhs = mul(r[0], l[i-2]) if i % 4 >= 2 else mul(l[0], r[i-2])
            v[i] = rhs ^ (R[i] if left else L[i])
            if left and i == 2:
                v[1] = v[2]
        if left:
            L = tuple(v)
        else:
            R = tuple(v)
    nl, nr = (len({e[j] for e in edges}) for j in (0, 1))
    bad = 0
    for l, r in edges:
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, k+1):
            rhs = mul(r[0], l[i-2]) if i % 4 in (2, 3) else mul(l[0], r[i-2])
            bad += (l[i] ^ r[i]) != rhs
    print("k, zero-edge return, distinct L/R/edges, failed/total (1):",
          k, (L, R) == (O, O), nl, nr, len(set(edges)), bad, len(edges)*(k-1))
    assert (L, R) == (O, O) and (nl, nr, len(set(edges)), bad) == (n, n, 2*n, 0)

walk(81)
walk(82)
```
