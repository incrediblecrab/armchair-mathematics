import json
from fractions import Fraction as F

m = 10
t = m * m
b = (F(1, t), F(-1, t))
h = (t, 1)
gamma = ((m, m), (1, -1))


def lyapunov(pi):
    q = [F(1) / (1 + hi**2 * p) for hi, p in zip(h, pi)]

    def entry(u, v):
        z = b[u] * b[v]
        return sum((z - qi) * row[u] * row[v]
                   for qi, row in zip(q, gamma)) / (1 - z)

    return entry(0, 0), entry(0, 1), entry(1, 1)


def power_at(i, q):
    return (F(1) / q - 1) / h[i]**2


s = b[0]**2
# Split: the two diagonal entries have signs s-q_i, and J12=0.
# Pooled: undo the nonzero column scalings by congruence. The resulting
# block has diagonal (s-q)/(1-s) and off-diagonal -(s+q)/(1+s),
# so its smaller eigenvalue is 2*(s*s-q)/(1-s*s).
split = sum(power_at(i, s) for i in range(2))
sparse = min(split, power_at(0, s*s), power_at(1, s*s))

# For any feasible encoder, put Q=diag(q_i), X=Gamma J^-1 Gamma^T.
# Taking determinants in B(J+Gamma^T Gamma)B = J+Gamma^T Q Gamma gives
# det(B)^2 = det(Q)*det(Q^-1+X)/det(I+X) >= det(Q), since Q^-1 >= I.
# Applying AM-GM to the two positive numbers pi_i + h_i^-2 gives:
lower = (F(2) / abs(b[0]*b[1]*h[0]*h[1])
         - sum(F(1, hi**2) for hi in h))

boundary = (power_at(0, F(1, t**3)), power_at(1, F(1, t)))
assert sum(boundary) == lower and lyapunov(boundary) == (0, 0, 0)
# Adding any epsilon*I to this boundary Pi strictly decreases Q.
# Since Gamma is invertible, the Lyapunov forcing becomes positive
# definite, hence so does J. Thus lower is the unrestricted infimum.
pi = tuple(p + F(1, 2) for p in boundary)
a, off, c = lyapunov(pi)
det_j = a*c - off**2

print(json.dumps({
    "violates": a > 0 and det_j > 0 and sum(pi) < sparse,
    "parameters": f"n=k=2, m={m}, t=m^2={t}",
    "value": (f"sparse_inf={sparse}; unrestricted_inf={lower}; "
              f"gap={sparse-lower}; witness_trace={sum(pi)}; "
              f"J11={a}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                     f"Gamma=[[{m},{m}],[1,-1]]; Pi=diag({pi[0]},{pi[1]})")
}))
