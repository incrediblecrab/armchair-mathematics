from fractions import Fraction as F
import json

t = 100
b = (F(1, 2*t**2), F(1, t**2))
h = (2*t**2, 1)
gamma = ((1, 1), (t*b[0], t*b[1]))
q = (8*t**6, 2*t**2)
pi = tuple(F(qi - 1, hi**2) for qi, hi in zip(q, h))
d = tuple(1 / (1 + hi**2 * p) for hi, p in zip(h, pi))

def j(a, c):
    z = b[a] * b[c]
    return sum(row[a] * row[c] * (z - di)
               for row, di in zip(gamma, d)) / (1 - z)

j11, j12, j22 = j(0, 0), j(0, 1), j(1, 1)
det_j = j11*j22 - j12**2

# On a sparse row's occupied block, (23) gives
# B_S (J_S + g^T g) B_S = J_S + d_i g^T g.
# Taking determinants gives prod(b_j^2) = (1+d_i*u)/(1+u),
# u = g J_S^{-1} g^T, hence d_i < prod(b_j^2) on a feasible block.
r1, r2 = (1 / x**2 for x in b)
pool_bound = (r1*r2 - 1) / h[0]**2
split_bound = (r1 - 1) / h[0]**2 + (r2 - 1) / h[1]**2
# The stronger channel is cheapest for pooling or for the larger mode.
# The split bound is approached with Gamma=I and powers just above it.
assert pool_bound == split_bound
sparse_inf = split_bound
gap = sparse_inf - sum(pi)

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": str(gap),
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"Pi=diag({pi[0]},{pi[1]}); "
        f"Gamma=[[1,1],[{gamma[1][0]},{gamma[1][1]}]]; "
        f"J=[[{j11},{j12}],[{j12},{j22}]]; det(J)={det_j}; "
        f"value=sparse_infimum-trace(Pi)={sparse_inf}-({sum(pi)})"
    )
}))
