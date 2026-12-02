import json
from fractions import Fraction as F

t = 100
a = (2 * t**2, t**2)
b = tuple(F(1, x) for x in a)
h = (a[0], 1)
gamma = ((2 * t, t), (1, 1))
pi = (2 * t**2 - F(1, 4 * t**4), 2 * t**2 - 1)
d = tuple(F(1) / (1 + hi**2 * p) for hi, p in zip(h, pi))

def j_entry(i, j):
    bij = b[i] * b[j]
    forcing = sum(row[i] * row[j] * (bij - di)
                  for row, di in zip(gamma, d))
    return forcing / (1 - bij)

u, v, w = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = u * w - v * v

# A singleton requires d < b_i^2. For two modes in one row, remove
# the nonzero column amplitudes by congruence. The remaining matrix is
# K_ij = (b_i*b_j-d)*M_ij, M_ij = 1/(1-b_i*b_j), with determinant
# det(M)*(1-d)*((b_0*b_1)^2-d). Since the b's are distinct, det(M)>0.
# Thus the common row requires 1+h^2*pi > (a_0*a_1)^2.
grouped = F((a[0] * a[1])**2 - 1, h[0]**2)
# In the cheaper split the larger source gain uses the stronger channel.
split = sum(F(ai**2 - 1, hi**2) for ai, hi in zip(a, h))
sparse_inf = min(grouped, split)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": u > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": (f"sparse_infimum={sparse_inf}; trace(Pi)={power}; "
              f"gap={gap}; J11={u}; det(J)={det_j}"),
    "construction": (f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
                     f"Pi=diag({pi[0]},{pi[1]}); Gamma={gamma}; "
                     f"J=[[{u},{v}],[{v},{w}]]")
}))
