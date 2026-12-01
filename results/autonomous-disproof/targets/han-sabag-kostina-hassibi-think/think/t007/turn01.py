from fractions import Fraction as Q
import json

t = 100
b = (Q(1, t**2), Q(2, t**2))
h = (t**2, 1)
pi = (t**2 - Q(1, t**4), 2*t**2 - 1)
g = ((t**3, t**3), (t**2, 2*t**2))
d = tuple(Q(1) / (1 + gain**2 * p) for gain, p in zip(h, pi))

def j_entry(i, j):
    z = b[i] * b[j]
    forcing = sum(g[r][i] * g[r][j] * (z - d[r]) for r in range(2))
    return forcing / (1 - z)  # Equation (23), entrywise.

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12**2

# A singleton on row r needs d[r] < b[j]^2. For both columns
# on that row, factor out their nonzero amplitudes by congruence.
# The resulting block has entries (b[i]*b[j]-d)/(1-b[i]*b[j]);
# its determinant has the sign of (1-d)*((b[0]*b[1])^2-d).
# Thus (b[0]*b[1])^2 is the strict upper threshold on d.
a, c = (1 / x**2 for x in b)
pooled = (a*c - 1) / h[0]**2
split = (a - 1) / h[0]**2 + (c - 1) / h[1]**2
# These are the cheapest orientations since a >= c and h[0] >= h[1].
sparse_inf = min(pooled, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": (f"sparse_inf={sparse_inf}; trace(Pi)={power}; gap={gap}; "
              f"J11={j11}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                     f"Pi=diag({pi[0]},{pi[1]}); Gamma(rows)={g}; "
                     f"J=[[{j11},{j12}],[{j12},{j22}]]")
}))
