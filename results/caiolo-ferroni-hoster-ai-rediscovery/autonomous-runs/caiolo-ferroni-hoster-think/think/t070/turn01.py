import json
import sympy as sp

q, x = sp.symbols("q x")
rank = 5
Q = 2**64

# Every rank-d interval is a subspace lattice. Its j-th level
# has Gaussian binomial size, computed one row at a time.
row = [1]
mu = [1]
reduced = [-1]
H = [1]

for d in range(1, rank + 1):
    row = [1] + [
        sp.expand(row[j - 1] + q**j * row[j]) for j in range(1, d)
    ] + [1]
    mu.append(sp.expand(-sum(row[j] * mu[j] for j in range(d))))

    # Reversal turns x^(d-j) in chi into x^j.
    kernel = (-1)**d * sum(row[j] * mu[j] * x**j for j in range(d + 1))
    quotient, remainder = sp.div(kernel, x - 1, x)
    assert remainder == 0
    reduced.append(quotient)

    # Off-diagonal part of reduced * H = -identity.
    H.append(sp.expand(sum(
        row[j] * reduced[j] * H[d - j] for j in range(1, d + 1)
    )))

h = H[rank]
A = h.coeff(x, 0)
B = sp.expand(h.coeff(x, 1) - 4*A)
C = sp.expand(h.coeff(x, 2) - 6*A - 2*B)
assert sp.expand(h - A*(1+x)**4 - B*x*(1+x)**2 - C*x**2) == 0

D = sp.Poly(B**2 - 4*A*C, q)
for p in (sp.Poly(A, q), sp.Poly(B, q), sp.Poly(C, q), D):
    assert not p.is_zero and all(c > 0 for c in p.coeffs())

a, b, c = (int(p.subs(q, Q)) for p in (A, B, C))
delta = int(D.eval(Q))
print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q=2^64={Q}",
    "value": f"gamma=({a}, {b}, {c}); B^2-4*A*C={delta}",
    "construction": (
        "PG(4,2^64): ground elements are all one-dimensional subspaces "
        "of F_(2^64)^5. The rank of a set is the dimension over F_(2^64) "
        "of the sum of its subspaces."
    )
}))
