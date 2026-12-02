import json
from fractions import Fraction as Q

t = 100
b = (Q(1, t**2), Q(2, t**2))
h = (t**2, 1)
pi = (Q(t**6 - 1, t**4), 2*t**2 - 1)
gamma = ((t, t), (1, 2))
d = tuple(Q(1) / (1 + gain**2 * p) for gain, p in zip(h, pi))

def j_entry(i, j):
    z = b[i] * b[j]
    return sum(row[i] * row[j] * (z - di)
               for row, di in zip(gamma, d)) / (1 - z)

j11, j12, j22 = j_entry(0, 0), j_entry(0, 1), j_entry(1, 1)
det_j = j11 * j22 - j12**2

# By (89), a nonempty row assigned S needs 1+h_i^2*pi_i > prod(b_j^-2).
# Packing is cheapest on the stronger channel. Splitting is cheapest
# with the harder mode (smaller b) on that channel.
packed = (1 / (b[0] * b[1])**2 - 1) / h[0]**2
split = sum((1 / bj**2 - 1) / gain**2 for bj, gain in zip(b, h))
gap = min(packed, split) - sum(pi)

print(json.dumps({
    "violates": j11 > 0 and det_j > 0 and gap > 0,
    "parameters": f"n=k=2, t={t}",
    "value": str(gap),
    "construction": (
        f"B=diag({b[0]},{b[1]}); H=diag({h[0]},{h[1]}); "
        f"Pi=diag({pi[0]},{pi[1]}); Gamma rows={gamma}; "
        f"J=[[{j11},{j12}],[{j12},{j22}]]; det(J)={det_j}; "
        f"sparse infimum={min(packed, split)}; mixed trace={sum(pi)}"
    )
}))
