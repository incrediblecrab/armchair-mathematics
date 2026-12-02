import json
from fractions import Fraction as Q

m = 100
b = (Q(1, m**2), Q(4, m**2))
h = (m**2, 1)
pi = (m**2 - Q(1, m**4), m**2 - 1)
gamma = ((2*m, 2*m), (1, 4))
d = tuple(Q(1) / (1 + hi**2 * p) for hi, p in zip(h, pi))

def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]

# Equation (23) entrywise: (1 - b_i*b_j) J_ij = L_ij.
L = [[sum(gamma[r][i] * gamma[r][j] * (b[i]*b[j] - d[r])
          for r in range(2)) for j in range(2)] for i in range(2)]
J = [[L[i][j] / (1 - b[i]*b[j]) for j in range(2)] for i in range(2)]
assert L[0][0] > 0 and det2(L) == Q(36*(9*m**2 - 25), m**8) > 0
feasible = min(pi) >= 0 and J[0][1] == J[1][0] and J[0][0] > 0 and det2(J) > 0

# For a sparse row assigned a nonempty set S, removing its nonzero
# column scalings gives the block (1-d)M - 11^T, M_ij = 1/(1-b_i*b_j).
# M is a positive definite Gram matrix since the b_i are distinct.
# M - 11^T = B_S M B_S, so the determinant lemma gives
# 1^T M^{-1} 1 = 1 - prod_{j in S} b_j^2. The block is therefore
# positive definite iff d < prod_{j in S} b_j^2.
u, v = (1 / (x*x) for x in b)
assert u >= v > 1 and h[0] >= h[1] > 0
grouped = (u*v - 1) / h[0]**2
split = (u - 1) / h[0]**2 + (v - 1) / h[1]**2
sparse_inf = min(grouped, split)
assert grouped == split == Q(m**4, 16) - Q(1, m**4)
gap = sparse_inf - sum(pi)

def matrix_text(a):
    return "[" + ",".join("[" + ",".join(map(str, row)) + "]" for row in a) + "]"

print(json.dumps({
    "violates": feasible and gap > 0,
    "parameters": f"n=k=2, m={m}",
    "value": f"sparse infimum minus feasible trace = {gap}",
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"Pi=diag({pi[0]},{pi[1]}); Gamma={matrix_text(gamma)}; "
        f"J={matrix_text(J)}; J11={J[0][0]}; det(J)={det2(J)}"
    )
}))
