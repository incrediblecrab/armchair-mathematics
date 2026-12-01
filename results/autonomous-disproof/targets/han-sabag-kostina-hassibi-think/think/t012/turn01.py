import json
from fractions import Fraction as F


def certificate(t):
    b = (F(1, t**2), F(2, t**2))
    h = (t**2, 1)
    gamma = ((t, t), (1, 2))
    pi = (F(t**6 - 1, t**4), F(2*t**2 - 1))
    d = tuple(1 / (1 + hr**2 * pr) for hr, pr in zip(h, pi))

    # Entrywise solution of (23); |b_i*b_j| < 1 ensures uniqueness.
    def entry(i, j):
        z = b[i] * b[j]
        return sum(row[i] * row[j] * (z - dr)
                   for row, dr in zip(gamma, d)) / (1 - z)

    a, c, e = entry(0, 0), entry(0, 1), entry(1, 1)
    det_j = a*e - c*c

    # For a sparse row with nonempty support S, its block of J is
    # congruent to (1-d)C - 11^T, where C_ij = 1/(1-b_i*b_j).
    # C is a positive definite Gram matrix of geometric sequences.
    # C - 11^T = B_S C B_S, so the determinant lemma gives
    # 1 - 1^T C^-1 1 = product(b_j^2 for j in S).
    # Thus block positivity is equivalent to d < that product.
    x, y = (bj**-2 for bj in b)
    # Grouping is cheapest on the stronger channel. Splitting is
    # cheapest with the larger requirement x on the stronger channel.
    grouped = (x*y - 1) / h[0]**2
    split = (x - 1) / h[0]**2 + (y - 1) / h[1]**2
    sparse_inf = min(grouped, split)
    power = sum(pi)
    gap = sparse_inf - power

    return {
        "violates": a > 0 and det_j > 0 and gap > 0,
        "parameters": f"n=k=2, t={t}",
        "value": (f"sparse_infimum={sparse_inf}; feasible_trace={power}; "
                  f"gap={gap}; J11={a}; det(J)={det_j}"),
        "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                         f"Gamma={gamma}; Pi=diag({pi[0]},{pi[1]}); "
                         f"J=[[{a},{c}],[{c},{e}]]"),
    }


print(json.dumps(certificate(100)))
