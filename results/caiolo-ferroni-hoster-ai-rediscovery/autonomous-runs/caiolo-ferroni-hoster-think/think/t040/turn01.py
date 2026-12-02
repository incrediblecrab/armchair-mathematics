import json
from sympy import Integer, expand, symbols

q = symbols("q")
rank = 5

# Every rank-d interval is a subspace lattice. N[d][j] counts its j-flats.
N = [[1]]
for d in range(1, rank + 1):
    prev = N[-1]
    N.append([1] + [expand(prev[j - 1] + q**j * prev[j])
                     for j in range(1, d)] + [1])

mu = [1]
for d in range(1, rank + 1):
    mu.append(-expand(sum(N[d][j] * mu[j] for j in range(d))))


def dual_chow_at(x):
    x = Integer(x)
    reduced = [-1]
    h = [1]
    for d in range(1, rank + 1):
        chi_rev = sum(N[d][j] * mu[j] * x**j for j in range(d + 1))
        reduced.append(expand((-1)**d * chi_rev / (x - 1)))
        # Off-diagonal part of reduced * h = -delta.
        h.append(expand(sum(N[d][j] * reduced[j] * h[d - j]
                            for j in range(1, d + 1))))
    return h[rank]


a = dual_chow_at(0)
c = dual_chow_at(-1)
b = expand((dual_chow_at(2) - 81*a - 4*c) / 18)

s = q**6 * sum(q**j for j in range(4))
assert expand(a - q**10) == 0
assert expand(a*c - s**2) == 0
assert expand(b - 3*s - 2*q**4 * sum(q**j for j in range(5))) == 0

Q = 65537
D = int((b**2 - 4*a*c).subs(q, Q))
print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={Q}",
    "value": str(D),
    "construction": (
        f"Over Z/{Q}Z, take all nonzero 5-vectors whose first nonzero "
        "coordinate is 1. A subset is independent exactly when its "
        "vectors are linearly independent over this field."
    ),
}))
