```python
import sympy as sp

x, t = sp.symbols("x t")

def diagram(parts):
    return {(i, j) for i, length in enumerate(parts, 1)
            for j in range(i, i + length)}

def ideal_data(P, e):
    cells = sorted(P)
    mark = 1 << cells.index(e)
    pred = [sum(1 << i for i, (r, c) in enumerate(cells)
                if (r == u and c < v) or (c == v and r < u))
            for u, v in cells]
    ideals = [s for s in range(1 << len(cells))
              if all(not (s >> i & 1) or p & s == p
                     for i, p in enumerate(pred))]
    ideals.sort(key=lambda s: (bool(s & mark), s))
    k = sum(not (s & mark) for s in ideals)
    Z = sp.Matrix([[int(a & b == a) for b in ideals] for a in ideals])
    return Z, k

def bern(f):
    p = sp.Poly(f, x)
    if p.is_zero:
        return ()
    d = p.degree()
    return tuple(sum(p.nth(i)*sp.binomial(d-i, j-i) for i in range(j+1))
                 for j in range(d+1))

# Compute K from the marked ideal-zeta blocks, independently of corner deletion.
def kernel(P, e):
    Z, k = ideal_data(P, e)
    Ainv, B = Z[:k, :k].inv(), Z[k:, k:]
    H = Ainv * Z[:k, k:]
    f = 0
    for i in range(len(P)+1):
        if H.is_zero_matrix:
            return sp.factor(f)
        f += H[0, -1]*x**i
        H = H - Ainv*H*B
    raise AssertionError("kernel series did not terminate")

def chain_certificate(P, e):
    Z, _ = ideal_data(P, e)
    M = Z - sp.eye(Z.rows)
    v = sp.eye(Z.rows)[0, :]
    counts = []
    for _ in P:
        v = v*M
        counts.append(v[-1])
    omega = sum(c*sp.ff(t, k)/sp.factorial(k) for k, c in enumerate(counts, 1))
    return counts, sp.factor(omega), sp.Poly(omega, t).nth(1)

for lam, mu, side, w in (
    ((4,3,1), (), "max", sp.Rational(3,4)),
    ((4,3,2,1), (2,), "min", sp.Rational(1,4)),
):
    P = diagram(lam) - diagram(mu)
    e = (1,4)
    d = 1 if side == "max" else -1
    corners = sorted((i,j) for i,j in P - {e}
                     if (i+d,j) not in P and (i,j+d) not in P)
    a, b = corners
    Ka, Kb = kernel(P-{a}, e), kernel(P-{b}, e)
    Kab = kernel(P-{a,b}, e)
    print("shape", lam, "/", mu, side, "a,b =", a, b)
    for name, f in (("first a", Ka), ("first b", Kb), ("delete both", Kab),
                    ("b after a", Kb-Kab), ("a after b", Ka-Kab),
                    ("full boundary sum", Ka+Kb-Kab)):
        print(name, "factor =", sp.factor(f), "Bernstein =", bern(f),
              "value at", w, "=", f.subs(x,w))
    c, omega, linear = chain_certificate(P, e)
    print("strict chain counts =", c, "Omega(t) =", omega, "[t]Omega =", linear)
    assert all(v >= 0 for v in sp.Poly(omega, t).all_coeffs())
    assert sp.integrate(kernel(P,e), (x,0,1)) == linear
```
