import json
from fractions import Fraction as F

m = F(1000)
b = (1 / m, 2 / m)
h = (m, F(1))


def matrix(f):
    return [[f(i, j) for j in range(2)] for i in range(2)]


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def powers(q):
    return tuple((x - 1) / g**2 for x, g in zip(q, h))


# For D=diag(1/q_i), X=Gamma J^{-1} Gamma^T, determinants in (23) give
# (det B)^2 = det(D) det(D^{-1}+X)/det(I+X) >= det(D), since D^{-1} >= I.
# Thus q1*q2 >= 1/(det B)^2. AM-GM minimizes q1/m^2 + q2 on the
# product boundary at q1/m^2 = q2.
q0 = (m**3 / 2, m / 2)
assert q0[0] * q0[1] * (b[0] * b[1])**2 == 1
assert q0[0] / m**2 == q0[1] > 1

# Fix row 1 of Gamma to (1,1). Zero forcing determines the Gram
# matrix U of row 2 entrywise: z*(1+U_ij) = 1/q1 + U_ij/q2.
z = matrix(lambda i, j: b[i] * b[j])
U = matrix(lambda i, j: (z[i][j] - 1/q0[0]) / (1/q0[1] - z[i][j]))
s, r = U[0]
assert s > 0 and det(U) == 0 and U[1][0] == r
# Hence row 2 is (sqrt(s), r/sqrt(s)); Gamma is invertible since r != s.
assert r != s

def lyapunov(q):
    return matrix(lambda i, j: (
        z[i][j] * (1 + U[i][j]) - 1/q[0] - U[i][j]/q[1]
    ) / (1 - z[i][j]))


assert lyapunov(q0) == [[0, 0], [0, 0]]
# For q=rho*q0, rho>1, the forcing becomes
# (1-1/rho)*Gamma^T diag(1/q0_i) Gamma > 0. Since B is stable, J > 0.
# Taking rho down to 1 proves that the product lower bound is the infimum.
unrestricted = sum(powers(q0))
rho = 1 + 2/m
q = tuple(rho * x for x in q0)
pi = powers(q)
J = lyapunov(q)

# For one occupied row, (89) requires q_i > product of b_j^{-2}
# over its assigned modes. With disjoint supports J is block diagonal,
# so these thresholds give the exact infimum for each assignment.
L, R = (1/x**2 for x in b)
sparse = min((L*R - 1)/m**2, L*R - 1,
             (L - 1)/m**2 + R - 1, (R - 1)/m**2 + L - 1)

gap = sparse - unrestricted
assert gap == (m/2 - 1)**2
print(json.dumps({
    "violates": min(pi) >= 0 and J[0][0] > 0 and det(J) > 0 and sum(pi) < sparse,
    "parameters": f"n=k=2, m={m}",
    "value": str(gap),
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"s={s}; r={r}; Gamma=[[1,1],[sqrt(s),r/sqrt(s)]]; "
        f"Pi=diag({pi[0]},{pi[1]}); "
        f"J=[[{J[0][0]},{J[0][1]}],[{J[1][0]},{J[1][1]}]]; "
        f"det(J)={det(J)}; trace(Pi)={sum(pi)}; "
        f"sparse inf={sparse}; unrestricted inf={unrestricted}; "
        f"sparse inf minus witness power={sparse - sum(pi)}"
    )
}))
