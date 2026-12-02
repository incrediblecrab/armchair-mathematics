import json
from fractions import Fraction as F

m = 100
b = (F(1, m**2), F(2, m**2))
h = (m**2, 1)
pi = (m**2 - F(1, m**4), 2*m**2 - 1)
gamma = ((m, m), (1, 2))
d = tuple(F(1) / (1 + gain**2 * p) for gain, p in zip(h, pi))

def lyapunov_entry(u, v):
    z = b[u] * b[v]
    r = sum(gamma[i][u] * gamma[i][v] * (z - d[i]) for i in range(2))
    return r / (1 - z)

j11 = lyapunov_entry(0, 0)
j12 = lyapunov_entry(0, 1)
j22 = lyapunov_entry(1, 1)
det_j = j11*j22 - j12**2

# For two modes on one row, remove its nonzero column factors by congruence.
# The resulting block K_uv=(b_u*b_v-d)/(1-b_u*b_v) has determinant
# det(M)*(1-d)*((b_0*b_1)^2-d), where M_uv=1/(1-b_u*b_v).
# M is positive definite (Gram of the two distinct geometric sequences).
# For a singleton, positivity just requires d < b_u^2.
load1, load2 = (1 / x**2 for x in b)
packed = (load1*load2 - 1) / h[0]**2
split = (load1 - 1) / h[0]**2 + (load2 - 1) / h[1]**2
# The reversed assignments cannot improve these: load1 >= load2, h[0] >= h[1].
sparse_inf = min(packed, split)
trace = sum(pi)
gap = sparse_inf - trace

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, m={m}",
    "value": str(gap),
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"Pi=diag({pi[0]},{pi[1]}); Gamma=[[{m},{m}],[1,2]]; "
        f"J=[[{j11},{j12}],[{j12},{j22}]]; det(J)={det_j}; "
        f"value = sparse infimum ({sparse_inf}) - feasible trace ({trace})"
    ),
}))
