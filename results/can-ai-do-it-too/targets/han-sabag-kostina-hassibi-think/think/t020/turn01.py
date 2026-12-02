import json
from fractions import Fraction as Q


def certificate(t):
    b = (Q(1, t**2), Q(2, t**2))
    h = (t**2, 1)
    gamma = ((t, t), (1, 2))
    pi = (t**2 - Q(1, t**4), 2*t**2 - 1)
    d = tuple(Q(1) / (1 + hi**2 * p) for hi, p in zip(h, pi))

    # Solve (23) entrywise; |b_i| < 1 ensures uniqueness.
    def entry(i, j):
        z = b[i] * b[j]
        return sum(row[i] * row[j] * (z - dr)
                   for row, dr in zip(gamma, d)) / (1 - z)

    j11, j12, j22 = entry(0, 0), entry(0, 1), entry(1, 1)
    det_j = j11 * j22 - j12**2

    # A singleton on row r needs d_r < b_i^2. For both modes on
    # one row, divide out its nonzero weights by diagonal congruence.
    # The resulting determinant, with d = d_r, is
    # (b1-b2)^2 (1-d) (b1^2*b2^2-d)
    # / ((1-b1^2)(1-b2^2)(1-b1*b2)^2).
    # Thus pooling needs and suffices to have d < b1^2*b2^2.
    load1, load2 = (1 / x**2 for x in b)
    pooled = (load1 * load2 - 1) / h[0]**2
    split = (load1 - 1) / h[0]**2 + (load2 - 1) / h[1]**2
    # Pool on the stronger channel, or split with the larger load there.
    # The reversed choices cannot lower either cost.
    assert pooled == split
    sparse_inf = min(pooled, split)
    gap = sparse_inf - sum(pi)

    return {
        "violates": j11 > 0 and det_j > 0 and gap > 0,
        "parameters": f"n=k=2, t={t}",
        "value": str(gap),
        "construction": (
            f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
            f"Pi=diag({pi[0]},{pi[1]}); Gamma=[[{t},{t}],[1,2]]; "
            f"J=[[{j11},{j12}],[{j12},{j22}]]; det(J)={det_j}; "
            f"sparse_infimum={sparse_inf}; feasible_trace={sum(pi)}"
        ),
    }


print(json.dumps(certificate(100)))
