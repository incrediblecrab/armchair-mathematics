import json
from fractions import Fraction as Q

m = 100
b = (Q(1, m**2), Q(2, m**2))
h = (m**2, 1)
pi = (Q(m**6 - 1, m**4), 4*m**2 - 1)
gamma = ((1, 1), (Q(1, m), Q(2, m)))
d = tuple(Q(1) / (1 + hi**2 * p) for hi, p in zip(h, pi))

# Solve (23) entrywise; |b_i*b_j| < 1 ensures uniqueness.
def j(i, k):
    z = b[i] * b[k]
    return sum(row[i] * row[k] * (z - dr)
               for row, dr in zip(gamma, d)) / (1 - z)

j00, j01, j11 = j(0, 0), j(0, 1), j(1, 1)
det_j = j00*j11 - j01**2

# Each nonempty sparse row support S gives a separate block of J.
# Removing the invertible diagonal column scalings gives (1-d)M-ee^T,
# where e is all ones and M_ij = 1/(1-b_i*b_j) on S. M is the positive
# definite Gram matrix of the distinct geometric sequences (b_i^t)_{t>=0}.
# M-ee^T = B_S M B_S gives 1-e^T M^{-1}e = prod_{i in S} b_i^2
# by the determinant lemma. Thus the block is PD iff d < prod_{i in S} b_i^2.
a, c = (1 / bi**2 for bi in b)
both = (a*c - 1) / h[0]**2             # Best single row: strongest channel.
split = (a-1) / h[0]**2 + (c-1) / h[1]**2  # Larger gain on stronger channel.
sparse_inf = min(both, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(pi) >= 0 and j00 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2; m={m}",
    "value": (f"sparse_infimum={sparse_inf}; feasible_power={power}; "
              f"gap={gap}; J[1,1] (one-based)={j00}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                     f"Pi=diag({pi[0]},{pi[1]}); "
                     f"Gamma=[[1,1],[{gamma[1][0]},{gamma[1][1]}]]; "
                     f"J=[[{j00},{j01}],[{j01},{j11}]]")
}))
