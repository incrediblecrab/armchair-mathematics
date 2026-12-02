import json
from fractions import Fraction as F

m = 100
b = (F(1, m**2), F(2, m**2))
h = (m**2, 1)
gamma = ((m, m), (1, 2))
pi = (F(m**6 - 1, m**4), F(2*m**2 - 1))
d = tuple(1 / (1 + hi**2 * p) for hi, p in zip(h, pi))

def j_entry(i, j):
    # Solve (23) entrywise; |b_i*b_j| < 1 ensures uniqueness.
    t = b[i] * b[j]
    return sum(row[i] * row[j] * (t - di)
               for row, di in zip(gamma, d)) / (1 - t)

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11*j22 - j12**2

# If both columns use one row, remove their nonzero scales by congruence.
# Writing x,y for the two b's and d for that row's inverse channel factor,
# the resulting determinant is
# (x-y)^2 (1-d) (x^2*y^2-d) / ((1-x^2)(1-y^2)(1-x*y)^2).
# Thus the block is positive definite iff d < x^2*y^2.
# If the columns split, J is diagonal and each used row needs d < b_j^2.
u, v = (x**-2 for x in b)
pool = (u*v - 1) / h[0]**2
split = (u - 1) / h[0]**2 + (v - 1) / h[1]**2
# These are the cheapest orientations since u >= v and h[0] >= h[1].
sparse_inf = min(pool, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, m={m}",
    "value": (f"sparse_infimum={sparse_inf}; feasible_trace={power}; "
              f"gap={gap}; J11={j11}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag{h}; "
                     f"Gamma={gamma}; Pi=diag({pi[0]},{pi[1]}); "
                     f"J=[[{j11},{j12}],[{j12},{j22}]]")
}))
