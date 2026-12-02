import json
from sympy import Matrix, Rational, diag, eye

m = 100
b1, b2 = Rational(1, m**2), Rational(2, m**2)
h1, h2 = m**2, 1
B = diag(b1, b2)
H = diag(h1, h2)
G = Matrix([[m, m], [1, 2]])
Pi = diag(m**2 - Rational(1, m**4), 2*m**2 - 1)

D = (eye(2) + H*Pi*H).inv()
F = B*G.T*G*B - G.T*D*G
J = Matrix(2, 2, lambda i, j: F[i, j] / (1 - B[i, i]*B[j, j]))
assert J == B*J*B + F
assert F[0, 0] == Rational(1, 2*m**2)
assert F.det() == Rational(3*(m**2 - 6), 2*m**8)

# For a sparse row with d = 1/(1+h_i^2*pi_i), dividing out its
# nonzero column scalings gives K_uv = (b_u*b_v-d)/(1-b_u*b_v).
# A singleton needs d < b_u^2. For both modes, det K equals
# (1-d)*((b1*b2)^2-d)*(b1-b2)^2 /
# ((1-b1^2)*(1-b2^2)*(1-b1*b2)^2), so d < (b1*b2)^2 is necessary
# and sufficient. The stronger channel takes both or the harder mode.
r1, r2 = b1**-2, b2**-2
grouped = (r1*r2 - 1) / h1**2
split = (r1 - 1) / h1**2 + (r2 - 1) / h2**2
assert grouped == split == Rational(m**4, 4) - Rational(1, m**4)

gap = min(grouped, split) - Pi.trace()
feasible = min(Pi[0, 0], Pi[1, 1]) >= 0 and J[0, 0] > 0 and J.det() > 0
matrices = (("B", B), ("H", H), ("Pi", Pi), ("Gamma", G), ("J", J))
print(json.dumps({
    "violates": bool(feasible and gap > 0),
    "parameters": f"n=k=2, m={m}",
    "value": str(gap),
    "construction": "; ".join(f"{name}={a.tolist()}" for name, a in matrices),
}))
