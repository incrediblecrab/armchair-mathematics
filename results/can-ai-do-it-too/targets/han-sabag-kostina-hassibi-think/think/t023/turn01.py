import json
from fractions import Fraction as F

t = 100
b = (F(1, t**2), F(2, t**2))
h = (t**2, 1)
gamma = ((t, t), (1, 2))
pi = (F(t**6 - 1, t**4), F(t**2 + 3))
d = tuple(1 / (1 + hi**2 * p) for hi, p in zip(h, pi))

# Solve (23) entrywise; all 1 - b[u]*b[v] are positive.
def j_entry(u, v):
    z = b[u] * b[v]
    return sum(g[u] * g[v] * (z - di) for g, di in zip(gamma, d)) / (1 - z)

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12**2

# By (67), a nonempty support S on row i requires
# pi[i] > (product(b[j]**-2 for j in S) - 1) / h[i]**2.
r1, r2 = (1 / x**2 for x in b)
together = (r1 * r2 - 1) / h[0]**2
# Since r1 >= r2 and h[0] >= h[1], this is the cheaper split.
split = (r1 - 1) / h[0]**2 + (r2 - 1) / h[1]**2
sparse_inf = min(together, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": (f"sparse_inf={sparse_inf}; mixed_trace={power}; gap={gap}; "
              f"J11={j11}; det(J)={det_j}"),
    "construction": ("B=diag(1,2)/t^2; H=diag(t^2,1); "
                     "Gamma=[[t,t],[1,2]]; Pi=diag(t^2-1/t^4,t^2+3); "
                     "J=[[J11,J12],[J12,J22]] with "
                     f"(J11,J12,J22)=({j11},{j12},{j22})")
}))
