import json
from sympy import Matrix, Rational as R, diag, expand, eye, symbols

t = 100
x, y = R(1, t**2), R(2, t**2)
B = diag(x, y)
H = diag(t**2, 1)
Pi = diag(R(t**6 - 1, t**4), 2*t**2 - 1)
G = Matrix([[1, 1], [R(1, t), R(2, t)]])

C = (eye(2) + H*Pi*H).inv()
F = B*G.T*G*B - G.T*C*G
J = Matrix(2, 2, lambda i, j: F[i, j] / (1 - B[i, i]*B[j, j]))
assert J == B*J*B + F
assert (t**6 * F)[0, 0] == R(t**2, 2)
assert (t**6 * F).det() == R(3*t**2, 2) - 9

# Both modes on one row: removing its nonzero column scalings
# by congruence leaves K, where c = 1/(1 + h_i^2*pi_i).
c = symbols("c")
K = Matrix(2, 2, lambda i, j:
           (B[i, i]*B[j, j] - c) / (1 - B[i, i]*B[j, j]))
den = (1 - x**2)*(1 - y**2)*(1 - x*y)**2
assert expand(den*K.det() - (x-y)**2*(1-c)*((x*y)**2-c)) == 0

# Hence K is positive definite iff c < (x*y)^2. A singleton
# needs c < b_j^2 by its diagonal entry. In the split case the
# larger requirement x^(-2)-1 is cheapest on the stronger channel.
both = ((x*y)**-2 - 1) / H[0, 0]**2
split = (x**-2 - 1) / H[0, 0]**2 + (y**-2 - 1) / H[1, 1]**2
assert both == split == R(t**4, 4) - R(1, t**4)
gap = min(both, split) - Pi.trace()

print(json.dumps({
    "violates": bool(J[0, 0] > 0 and J.det() > 0 and gap > 0),
    "parameters": f"n=k=2, t={t}",
    "value": str(gap),
    "construction": "; ".join(f"{name}={M.tolist()}" for name, M in
                              [("B", B), ("H", H), ("Pi", Pi),
                               ("Gamma", G), ("J", J)])
}))
