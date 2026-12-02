import json
from fractions import Fraction as Q

m = 100
b = [Q(1, 2*m**2), Q(1, m**2)]
h = [2*m**2, 1]
gamma = [[2*m, 2*m], [1, 2]]
q = [8*m**6, 2*m**2]
pi = [Q(qi - 1, hi**2) for qi, hi in zip(q, h)]
d = [1 / (1 + hi**2 * p) for hi, p in zip(h, pi)]

def lyapunov_entry(j, k):
    t = b[j] * b[k]
    forcing = sum(row[j] * row[k] * (t - di)
                  for row, di in zip(gamma, d))
    return forcing / (1 - t)

j11 = lyapunov_entry(0, 0)
j12 = lyapunov_entry(0, 1)
j22 = lyapunov_entry(1, 1)
det_j = j11*j22 - j12**2

# For two modes on one row, divide out its nonzero column multipliers.
# The resulting block has K[j,k] = (b[j]*b[k]-d)/(1-b[j]*b[k]).
# Its determinant has the sign of (1-d)*((b[0]*b[1])**2-d);
# below the product threshold both diagonal entries are positive.
# For a singleton the threshold is simply d < b[j]**2.
x, y = (v**-2 for v in b)
together = (x*y - 1) / h[0]**2
split = (x - 1) / h[0]**2 + (y - 1) / h[1]**2
# x >= y and h[0] >= h[1], so reversing either assignment cannot help.
sparse_inf = min(together, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(pi) >= 0 and j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, m={m}",
    "value": (f"sparse_inf={sparse_inf}; mixed_trace={power}; "
              f"gap={gap}; J11={j11}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                     f"Pi=diag({pi[0]},{pi[1]}); Gamma={gamma}")
}))
