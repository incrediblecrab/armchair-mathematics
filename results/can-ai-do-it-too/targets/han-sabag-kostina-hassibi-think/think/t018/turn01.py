import json
from fractions import Fraction as Q

t = 100
b = (Q(1, t**2), Q(2, t**2))
h = (t**2, 1)
gamma = ((t, t), (1, 2))
pi = (Q(t**6 - 1, t**4), 2*t**2 - 1)
d = tuple(Q(1) / (1 + hi**2 * p) for hi, p in zip(h, pi))

def j(a, c):
    z = b[a] * b[c]
    return sum((z - di) * row[a] * row[c]
               for di, row in zip(d, gamma)) / (1 - z)

j11, j12, j22 = j(0, 0), j(0, 1), j(1, 1)
det_j = j11 * j22 - j12**2

# A singleton on row i needs d_i < b_j^2. For both columns on
# row i, after dividing out their nonzero scalings, the determinant
# of J is a positive factor times (1-d_i)*((b[0]*b[1])^2-d_i).
# Thus (67) gives the following infima, not attained minima.
fast, slow = (1 / x**2 for x in b)
pooled = (fast * slow - 1) / h[0]**2
split = (fast - 1) / h[0]**2 + (slow - 1) / h[1]**2
# Pooling on the weaker channel or swapping the split cannot cost less.
sparse_inf = min(pooled, split)
gap = sparse_inf - sum(pi)

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": str(gap),
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"Pi=diag({pi[0]},{pi[1]}); Gamma={gamma}; "
        f"J11={j11}; det(J)={det_j}; sparse_infimum={sparse_inf}; "
        "value=sparse_infimum-trace(Pi)"
    )
}))
