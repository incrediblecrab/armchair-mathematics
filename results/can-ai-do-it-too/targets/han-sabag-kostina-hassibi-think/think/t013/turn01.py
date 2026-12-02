from fractions import Fraction as F
import json


def certificate(m):
    b = (F(1, m**2), F(2, m**2))
    h = (m**2, 1)
    gamma = ((m, m), (1, 2))
    pi = (F(m**6 - 1, h[0]**2), F(2 * m**2 - 1))
    d = tuple(1 / (1 + hi**2 * p) for hi, p in zip(h, pi))

    def j_entry(s, t):
        u = b[s] * b[t]
        return sum(gamma[i][s] * gamma[i][t] * (u - d[i])
                   for i in range(2)) / (1 - u)

    x, y, z = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
    det_j = x * z - y * y

    # A singleton on row i needs d[i] < b[j]^2. For both modes
    # on one row, divide out the nonzero column scalings. The resulting
    # kernel K_st=(b[s]*b[t]-d)/(1-b[s]*b[t]) has determinant
    # (1-d)*((b[0]*b[1])^2-d)*det([1/(1-b[s]*b[t])]), whose last
    # factor is positive for distinct b. Thus both need d < (b[0]*b[1])^2.
    r = tuple(1 / bj**2 for bj in b)
    grouped = min((r[0] * r[1] - 1) / hi**2 for hi in h)
    split = min((r[0] - 1) / h[i]**2 + (r[1] - 1) / h[1-i]**2
                for i in range(2))
    gap = min(grouped, split) - sum(pi)

    return {
        "violates": min(pi) >= 0 and x > 0 and det_j > 0 and gap > 0,
        "parameters": f"n=k=2, m={m}",
        "value": f"sparse_inf - Tr(Pi) = {gap}; J11 = {x}; det(J) = {det_j}",
        "construction": (
            f"B=diag({b[0]},{b[1]}); H=diag({h[0]},1); "
            f"Pi=diag({pi[0]},{pi[1]}); Gamma=[[{m},{m}],[1,2]]; "
            f"J=[[{x},{y}],[{y},{z}]]"
        ),
    }


print(json.dumps(certificate(1000)))
