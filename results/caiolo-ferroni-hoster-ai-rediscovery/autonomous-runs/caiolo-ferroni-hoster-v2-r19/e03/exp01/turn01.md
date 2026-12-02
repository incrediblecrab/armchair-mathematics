```python
from math import comb
from itertools import count
import sympy as sp

z = sp.Symbol("z")

def upper_entry(D, terms):
    # Q H* = R on an upper interval of rank D; include the top separately.
    h = [0] * (D + 1)
    h[D] = (-1)**D
    for jump, multiplicity, upper in [(D, 1, [1]), *terms]:
        c = -multiplicity * (-1)**jump
        for i, a in enumerate(upper):
            for j in range(jump + 1):
                h[i + j] += c * a
    assert h.pop() == 0
    return h

def spike_endpoint(r, fully_relaxed):
    legs, partial = {}, {}
    for i in range(r - 2, 0, -1):
        legs[i] = upper_entry(r - i - 1, [
            (j - i, comb(r - i, j - i), legs[j])
            for j in range(i + 1, r - 1)
        ])
    for i in range(r - 2, -1, -1):
        terms = [(j - i, comb(r - i, j - i) * 2**(j - i), partial[j])
                 for j in range(i + 1, r - 1)]
        terms += [(j + 1 - i, comb(r - i, j - i), legs[j])
                  for j in range(max(i, 1), r - 1)]
        # Each odd transversal extending this partial transversal contributes
        # one hyperplane before relaxation, or r-i hyperplanes after it.
        n = 2**(r - i - 1) * (r - i if fully_relaxed else 1)
        terms.append((r - 1 - i, n, [1]))
        partial[i] = upper_entry(r - i, terms)
    return partial[0]

def uniform_F(d, n):
    # Proposition 6.9, with Eulerian coefficients generated independently.
    f = [comb(n - 1, d - 1)] + [0] * d
    A = [1]
    for j in range(d):
        c = comb(n, j) * comb(n - j - 1, d - j - 1)
        for k, a in enumerate(A):
            for h in range(1, d - j + 1):
                f[k + h] += c * a
        A = [(k + 1) * (A[k] if k < len(A) else 0)
             + (j + 1 - k) * (A[k - 1] if k else 0)
             for k in range(j + 1)]
    return f

def gamma(h):
    d = len(h) - 1
    assert h == h[::-1]
    w, g = h[:], []
    for k in range(d // 2 + 1):
        a = w[k]
        g.append(a)
        for j in range(d - 2*k + 1):
            w[k + j] -= a * comb(d - 2*k, j)
    assert not any(w)
    return g

def poly(g):
    return sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)

def separators(p, q):
    d = p.degree()
    roots = [f.intervals(eps=sp.Rational(1, 10**12)) for f in (p, q)]
    if not all(len(row) == d and all(m == 1 and b < 0 for (a, b), m in row)
               for row in roots):
        return None
    sep = []
    for i in range(d - 1):
        lo = max(row[i][0][1] for row in roots)
        hi = min(row[i + 1][0][0] for row in roots)
        if lo >= hi:
            return None
        for den in count(1):
            num = sp.ceiling(hi * den) - 1
            if num > lo * den:
                sep.append(sp.Rational(num, den))
                break
    for f in (p, q):
        signs = [sp.sign(f.LC()) * (-1)**d]
        signs += [sp.sign(f.eval(s)) for s in [*sep, 0]]
        assert all(a*b == -1 for a, b in zip(signs, signs[1:]))
    return sep

def variations(values):
    signs = [sp.sign(v) for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

for r in range(9, 14):
    N = 2**(r - 1)
    h0, hN = (spike_endpoint(r, full) for full in (False, True))
    delta = [r*a - b for a, b in zip(uniform_F(r - 1, r - 1),
                                     uniform_F(r - 1, r))]
    assert hN == [a + N*b for a, b in zip(h0, delta)]
    g0, step, gN = map(gamma, (h0, delta, hN))
    print("r =", r, "N =", N, "Gamma0 ascending =", g0, "step =", step)
    sep = separators(poly(g0), poly(gN))
    if sep is not None:
        print("common strict negative separators:", sep, "; certified t count:", N + 1)
    else:
        for t in range(N + 1):
            g = [a + t*b for a, b in zip(g0, step)]
            D = poly(g).sqf_part().to_field()
            seq = D.sturm()
            vm = variations([f.LC() * (-1)**f.degree() for f in seq])
            v0 = variations([f.eval(0) for f in seq])
            if vm - v0 < D.degree():
                print("HIT: r, t, Gamma, deg D, V(-inf), V(0):",
                      r, t, g, D.degree(), vm, v0)
                break
        else:
            print("all", N + 1, "integer t passed squarefree Sturm")
```
