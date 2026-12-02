import json
from fractions import Fraction as Q


def certificate(t):
    if t < 3:
        raise ValueError("This family requires t >= 3.")

    b = (Q(1, t**2), Q(2, t**2))
    h = (t**2, 1)
    gamma = ((1, 1), (Q(1, t), Q(2, t)))
    pi = (Q(t**6 - 1, t**4), 2*t**2 - 1)
    d = tuple(Q(1) / (1 + gain**2 * p) for gain, p in zip(h, pi))

    # Solve (23) entrywise; all 1 - b[u]*b[v] are strictly positive.
    def j(u, v):
        x = b[u] * b[v]
        return sum((x - di) * row[u] * row[v]
                   for di, row in zip(d, gamma)) / (1 - x)

    j00, j01, j11 = j(0, 0), j(0, 1), j(1, 1)
    det_j = j00*j11 - j01**2

    # For a pooled row, divide out its nonzero column scalings.
    # The resulting kernel K_uv = (b_u*b_v - d)/(1 - b_u*b_v) has
    # det K = (b0-b1)^2 (1-d) ((b0*b1)^2-d) /
    #         ((1-b0^2)(1-b1^2)(1-b0*b1)^2).
    # Thus pooling needs d < (b0*b1)^2; a singleton needs d < b_u^2.
    a0, a1 = (x**-2 for x in b)
    pooled = (a0*a1 - 1) / h[0]**2
    # Since a0 > a1 and h[0] > h[1], the cheaper split pairs a0 with h[0].
    split = (a0 - 1) / h[0]**2 + (a1 - 1) / h[1]**2
    sparse_inf = min(pooled, split)
    trace = sum(pi)
    gap = sparse_inf - trace

    return {
        "violates": min(pi) >= 0 and j00 > 0 and det_j > 0 and gap > 0,
        "parameters": f"n=k=2, t={t}",
        "value": (f"sparse_infimum={sparse_inf}; feasible_trace={trace}; "
                  f"gap={gap}; J11={j00}; det(J)={det_j}"),
        "construction": (
            f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
            f"Pi=diag({pi[0]},{pi[1]}); "
            f"Gamma=[[1,1],[{gamma[1][0]},{gamma[1][1]}]]; "
            f"J=[[{j00},{j01}],[{j01},{j11}]]"
        ),
    }


if __name__ == "__main__":
    print(json.dumps(certificate(100)))
