```python
from math import comb
import sympy as s

u, t = s.symbols("u t")
U = s.Poly(u, u, domain=s.ZZ)
one, zero = U**0, U*0
N = 13
pw = [U**i for i in range(N + 1)]
H, B, row = [[one]], [None, [one]], [one]
half = s.Rational(1, 2)

def variations(signs):
    a = [v for v in signs if v]
    return sum(v != w for v, w in zip(a, a[1:]))

def sturm_sample(A, v):
    p = s.Poly.from_list([a.eval(v) for a in reversed(A)], t, domain=s.QQ)
    chain = p.sqf_part().sturm()
    return (p.degree(), chain[0].degree(),
            variations([(-1)**f.degree() * s.sign(f.LC()) for f in chain]),
            variations([s.sign(f.TC()) for f in chain]))

def disc_certificate(D):
    # Positive y maps bijectively to 0 < u < 1/2 by u=y/(2+2y).
    assert D.eval(0) != 0 and D.eval(half) != 0
    a = list(map(int, reversed(D.all_coeffs())))
    if variations([s.sign(v) for v in a]) == 0:
        return "zero monomial sign variations", []
    d = len(a) - 1
    w = [v * 2**(d-k) for k, v in enumerate(a)]
    b = [sum(w[k]*comb(d-k, j-k) for k in range(j+1)) for j in range(d+1)]
    var = variations([s.sign(v) for v in b])
    if not var:
        return "zero transformed sign variations", []
    return f"{var} transformed variations; exact isolation", D.intervals(inf=0, sup=half)

for r in range(1, N + 1):
    row = [one] + [row[d-1] + pw[d]*row[d] for d in range(1, r)] + [one]
    if r > 1:
        b = B[-1]
        B.append([v - pw[r-1]*w for v, w in zip([zero]+b, b+[zero])])

    # H[r] is q^(-binom(r,2)) H_r: the normalized kernel is prod(x-u^i).
    h = [zero]*r
    for d in range(1, r+1):
        for i, b in enumerate(B[d]):
            c = row[d]*b
            for j, v in enumerate(H[r-d]):
                h[i+j] = h[i+j] + c*v
    assert h == h[::-1] and h[0] == one
    H.append(h)
    if r < 5:
        continue
    rem, A = h.copy(), []
    for k in range((r-1)//2+1):
        c = rem[k]
        A.append(c.exquo(pw[k]))
        for i in range(r-2*k):
            rem[k+i] = rem[k+i] - c*comb(r-1-2*k, i)
    assert not any(v.as_expr() for v in rem)
    assert [a.eval(0) for a in A] == [comb(r-1-k, k) for k in range(len(A))]
    assert A[0] == one and all(c >= 0 for c in A[-1].all_coeffs())

    F = s.Poly.from_list([a.as_expr() for a in reversed(A)], t, domain=s.ZZ.poly_ring(u))
    D = s.Poly(F.discriminant(), u, domain=s.ZZ)
    method, roots = disc_certificate(D)
    if r == 5:
        print("rank 5 scaled gamma, ascending:", [a.as_expr() for a in A])
        print("rank 5 discriminant:", D.as_expr())
    print("r =", r, "degree_t =", F.degree(), "degree_u(disc) =", D.degree(),
          "discriminant certificate:", method, "isolated roots:", roots,
          "sample u=1/3 (deg, sqf_deg, V(-inf), V(0)):",
          sturm_sample(A, s.Rational(1,3)), flush=True)
    if roots:
        break
```
