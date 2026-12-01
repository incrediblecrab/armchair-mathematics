import json
import sympy as sp

q, x = sp.symbols("q x")
rank = 5

# G[n][j] counts j-dimensional subspaces of an n-dimensional space.
# Every interval of rank n is itself a subspace lattice of rank n.
G = [[1]]
mu = [1]
H = [1]
reduced = [None]
for n in range(1, rank + 1):
    prev = G[-1]
    row = [1] + [sp.expand(prev[j - 1] + q**j * prev[j])
                 for j in range(1, n)] + [1]
    G.append(row)
    mu.append(-sp.expand(sum(row[j] * mu[j] for j in range(n))))

    # Reversing chi changes x^(n-j) to x^j; the sign twist is (-1)^n.
    kernel = (-1)**n * sum(row[j] * mu[j] * x**j for j in range(n + 1))
    reduced.append(sp.div(kernel, x - 1, x)[0])
    assert sp.expand((x - 1) * reduced[n] - kernel) == 0

    # Off-diagonal part of bar(kernel) * H = -identity.
    H.append(sp.expand(sum(row[j] * reduced[j] * H[n - j]
                           for j in range(1, n + 1))))

h = H[rank]
A = h.coeff(x, 0)
B = sp.expand(h.coeff(x, 1) - 4*A)
C = sp.expand(h.coeff(x, 2) - 6*A - 2*B)
assert sp.expand(h - A*(1 + x)**4 - B*x*(1 + x)**2 - C*x**2) == 0

D = sp.Poly(B**2 - 4*A*C, q)
for p in (sp.Poly(A, q), sp.Poly(B, q), sp.Poly(C, q), D):
    # A nonzero polynomial with nonnegative coefficients is positive at q > 0.
    assert p.LC() > 0 and all(c >= 0 for c in p.all_coeffs())

Q = 2**31 - 1  # prime, so the field is just integers modulo Q
a, b, c = (int(f.subs(q, Q)) for f in (A, B, C))
delta = int(D.eval(Q))
assert delta == b*b - 4*a*c

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={Q}",
    "value": f"gamma=({a},{b},{c}); B^2-4AC={delta}",
    "construction": (
        f"Over Z/{Q}Z take as columns all nonzero length-5 vectors whose "
        "first nonzero entry is 1. A set of columns is independent exactly "
        "when it is linearly independent over this field."
    )
}))
