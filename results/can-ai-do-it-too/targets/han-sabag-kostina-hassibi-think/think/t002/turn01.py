import json
from fractions import Fraction as Q

t = 100
b = (Q(1, t**2), Q(4, t**2))
h = (t**2, 1)
pi = (t**2, t**2)
gamma = ((2*t, 2*t), (1, 4))
d = tuple(Q(1, 1 + gain**2 * p) for gain, p in zip(h, pi))


def j_entry(i, j):
    z = b[i] * b[j]
    forcing = sum((z - dr) * row[i] * row[j]
                  for dr, row in zip(d, gamma))
    return forcing / (1 - z)


j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12**2

# For a singleton on a row with noise factor d, (23) requires d < b_i^2.
# For two modes x,y on one row, divide out the nonzero column scalings.
# The resulting determinant from (23) is
# (x-y)^2 (1-d) (x^2*y^2-d) / ((1-x^2)(1-y^2)(1-x*y)^2).
# Thus positivity requires and suffices that d < x^2*y^2.
u, v = (x**-2 for x in b)
pooled = (u*v - 1) / h[0]**2
# u > v, so assigning u to the stronger channel is the cheaper split.
split = (u - 1) / h[0]**2 + (v - 1) / h[1]**2
sparse_inf = min(pooled, split)
assert pooled == split == Q(t**4, 16) - Q(1, t**4)

power = sum(pi)
gap = sparse_inf - power
print(json.dumps({
    "violates": j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": (f"sparse_inf={sparse_inf}; dense_power={power}; "
              f"gap={gap}; J11={j11}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]}, {b[1]}); H=diag{h}; "
                     f"Pi=diag{pi}; Gamma(rows)={gamma}")
}))
