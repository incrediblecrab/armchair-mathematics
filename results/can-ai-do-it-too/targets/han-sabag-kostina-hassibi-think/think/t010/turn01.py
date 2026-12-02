import json
from fractions import Fraction as F

t = 100
m = t * t
b = (F(1, m), F(-1, m))
h = (m, 1)
pi = (m, m)
gamma = ((t, t), (1, -1))
d = tuple(F(1, 1 + hi * hi * p) for hi, p in zip(h, pi))

def j_entry(u, v):
    z = b[u] * b[v]
    return sum(gamma[i][u] * gamma[i][v] * (z - d[i])
               for i in range(2)) / (1 - z)

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12 * j12

# By (67), a nonempty support S requires 1 + h_i^2*pi_i > prod(b_j^-2).
factor = 1 / b[0]**2  # Both modes have the same squared inverse gain.
pooled = (factor**2 - 1) / max(h)**2
split = (factor - 1) * sum(F(1, hi**2) for hi in h)
sparse_inf = min(pooled, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}, m=t^2={m}",
    "value": (f"sparse_infimum={sparse_inf}; mixed_power={power}; "
              f"gap={gap}; J11={j11}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({m},1); "
                     f"Pi=diag({m},{m}); Gamma=[[{t},{t}],[1,-1]]; "
                     f"J=[[{j11},{j12}],[{j12},{j22}]]")
}))
