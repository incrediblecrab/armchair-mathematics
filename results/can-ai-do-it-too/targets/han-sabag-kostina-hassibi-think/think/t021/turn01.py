import json
from fractions import Fraction as F

m = 100
b = (F(1, m**2), F(2, m**2))
h = (m**2, 1)
gamma = ((m, m), (1, 2))
pi = (F(m**2, 2) - F(1, m**4), 2*m**2 - 1)
d = tuple(F(1) / (1 + hi**2 * p) for hi, p in zip(h, pi))

def j_entry(u, v):
    t = b[u] * b[v]
    w = sum(row[u] * row[v] * (t - di) for row, di in zip(gamma, d))
    return w / (1 - t)  # Equation (23), solved entrywise.

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12**2

# A singleton on row i needs d_i < b_j^2. For both columns on row i,
# the block determinant has sign (1-d_i)*(b[0]^2*b[1]^2-d_i);
# below the product threshold both diagonal entries are positive.
a, c = (1 / bj**2 for bj in b)
both = (a*c - 1) / h[0]**2
split = (a - 1) / h[0]**2 + (c - 1) / h[1]**2
# Since a >= c and h[0] >= h[1], swapping rows cannot lower either cost.
sparse_inf = min(both, split)
gap = sparse_inf - sum(pi)

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, m={m}",
    "value": str(gap),
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"Pi=diag({pi[0]},{pi[1]}); Gamma=[[{m},{m}],[1,2]]; "
        f"J=[[{j11},{j12}],[{j12},{j22}]]; det(J)={det_j}; "
        f"value = sparse infimum ({sparse_inf}) minus dense trace ({sum(pi)})"
    )
}))
