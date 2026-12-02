import json
from sympy import expand, symbols

q = symbols("q")
r = 5

# G[n][k] counts k-dimensional subspaces in an n-dimensional interval.
G = [[1]]
for n in range(1, r + 1):
    p = G[-1]
    G.append([1] + [expand(p[k - 1] + q**k * p[k])
                    for k in range(1, n)] + [1])

mu = [1]
for n in range(1, r + 1):
    mu.append(expand(-sum(G[n][k] * mu[k] for k in range(n))))


def dual_chow_at(x):
    reduced = [None]
    h = [1]
    for n in range(1, r + 1):
        # chi_rev = sum_k G[n][k] mu[k] x^k. Its value at 1 is zero,
        # so divide by x-1 using (x^k-1)/(x-1), valid even at x=1.
        reduced.append(expand((-1)**n * sum(
            G[n][k] * mu[k] * sum(x**j for j in range(k))
            for k in range(1, n + 1)
        )))
        # Off-diagonal recursion for H = -(reduced kernel)^(-1).
        h.append(expand(sum(G[n][k] * reduced[k] * h[n - k]
                            for k in range(1, n + 1))))
    return h[r]


A = dual_chow_at(0)
C = dual_chow_at(-1)
B = expand((dual_chow_at(1) - 16*A - C) / 4)
delta = expand(B**2 - 4*A*C)

S = q**6 * (1 + q + q**2 + q**3)
T = q**4 * (1 + q + q**2 + q**3 + q**4)
assert A == q**10 and expand(A*C - S**2) == 0
assert expand(B - 3*S - 2*T) == 0
assert expand(delta - (S + 2*T)*(5*S + 2*T)) == 0
# T/S = 1/q + 1/(q^2*(1+q+q^2+q^3)), so B^2/(4AC) decreases to 9/4.

prime = 65537
value = int(delta.subs(q, prime))
print(json.dumps({
    "violates": value < 0,
    "parameters": f"rank=5, q={prime}",
    "value": str(value),
    "construction": (
        f"PG(4,{prime}): take all nonzero length-5 vectors modulo {prime} "
        "whose first nonzero coordinate is 1. A subset is independent "
        f"exactly when its vectors are linearly independent modulo {prime}."
    ),
}))
