import json
import sympy as sp

m = 10
a = sp.Integer(m * m)
I = sp.eye(2)
B = sp.diag(1 / a, -1 / a)
H = sp.diag(a, 1)
G = sp.Matrix([[m, m], [1, -1]])

def forcing(Pi):
    D = (I + H * Pi * H).inv()
    return B * G.T * G * B - G.T * D * G

# On a one-row support S, (89) gives the exact threshold
# 1 + h_i^2*pi_i > (product of b_j over S)^(-2).
# The stronger row is cheapest for sharing; split order is immaterial.
shared = (B.det()**-2 - 1) / H[0, 0]**2
split = sum((B[i, i]**-2 - 1) / H[i, i]**2 for i in range(2))
sparse_inf = min(shared, split)

# For any feasible encoder, put D=(I+H*Pi*H)^(-1), Z=G*J^(-1)*G.T.
# Taking determinants of B*(J+G.T*G)*B = J+G.T*D*G gives
# det(B)^2 = det(D)*det(D^(-1)+Z)/det(I+Z) >= det(D).
# Thus (pi_1+a^(-2))*(pi_2+1) >= a^2, giving this bound by AM-GM.
unrestricted_inf = 2*a - 1 - a**-2
Pi0 = sp.diag(a - a**-2, a - 1)
assert Pi0.trace() == unrestricted_inf and forcing(Pi0) == sp.zeros(2)
# Adding any epsilon*I strictly decreases D. Since G is invertible,
# the forcing becomes positive definite, so the bound is the infimum.
assert G.det() != 0

Pi = Pi0 + I / 2
R = forcing(Pi)
J = sp.Matrix(2, 2, lambda i, j: R[i, j] / (1 - B[i, i]*B[j, j]))
assert J == J.T and J == B*J*B + R

minor1, minor2 = J[0, 0], J.det()
gap = sparse_inf - Pi.trace()
print(json.dumps({
    "violates": bool(minor1 > 0 and minor2 > 0 and gap > 0),
    "parameters": f"n=k=2, m={m}, a=m^2={a}",
    "value": (f"sparse_inf={sparse_inf}; unrestricted_inf={unrestricted_inf}; "
              f"witness_trace={Pi.trace()}; sparse_inf-witness_trace={gap}; "
              f"J leading principal minors=({minor1}, {minor2})"),
    "construction": (f"B={B.tolist()}; H={H.tolist()}; Pi={Pi.tolist()}; "
                     f"Gamma={G.tolist()}; J={J.tolist()}")
}))
