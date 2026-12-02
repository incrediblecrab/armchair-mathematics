from fractions import Fraction as F
import json

m = 100
t = m * m
b = (F(1, t), F(2, t))
h = (t, 1)
gamma = ((m, m), (1, 2))
pi = (t - F(1, t * t), 2 * t - 1)
d = tuple(F(1) / (1 + gain**2 * p) for gain, p in zip(h, pi))

def j_entry(a, c):
    z = b[a] * b[c]
    return sum(g[a] * g[c] * (z - di) for g, di in zip(gamma, d)) / (1 - z)

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12**2

# By (67), row i with support S has power infimum
# (prod(b[j]**-2 for j in S) - 1) / h[i]**2, independent of column weights.
a, c = (v**-2 for v in b)
both = (a * c - 1) / h[0]**2
split = (a - 1) / h[0]**2 + (c - 1) / h[1]**2
# Both on the weaker channel costs more, as does reversing the split
# since a > c and h[0] > h[1].
sparse_inf = min(both, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, m={m}, t=m^2={t}",
    "value": (f"sparse_inf={sparse_inf}; mixed_power={power}; gap={gap}; "
              f"J11={j11}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                     f"Pi=diag({pi[0]},{pi[1]}); Gamma rows={gamma}; J from (23)")
}))
