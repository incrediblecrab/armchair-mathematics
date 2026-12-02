import json
from itertools import accumulate

q = 2**31 - 1  # A Mersenne prime.
rank = 5

# Every rank-d interval is a d-dimensional subspace lattice.
# G[d][i] counts its intermediate subspaces of relative rank i.
G = [[1]]
for d in range(1, rank + 1):
    prev = G[-1]
    G.append([1] + [prev[i - 1] + q**i * prev[i] for i in range(1, d)] + [1])

mu = [1]
reduced = [[-1]]
H = [[1]]  # Polynomial coefficients in ascending order.
for d in range(1, rank + 1):
    counts = G[d]
    mu.append(-sum(counts[i] * mu[i] for i in range(d)))

    # Reversing chi puts counts[i]*mu[i] at degree i. Then sign-twist.
    kernel = [(-1)**d * counts[i] * mu[i] for i in range(d + 1)]
    assert sum(kernel) == 0
    reduced.append([-s for s in accumulate(kernel[:-1])])  # Divide by x-1.

    # Off-diagonal recursion from reduced * H = -identity.
    h = [0] * d
    for i in range(1, d + 1):
        for j, a in enumerate(reduced[i]):
            for k, b in enumerate(H[d - i]):
                h[j + k] += counts[i] * a * b
    H.append(h)

A, h1, h2, h3, h4 = H[rank]
assert (h4, h3) == (A, h1)
B = h1 - 4 * A
C = h2 - 6 * A - 2 * B
D = B * B - 4 * A * C

s = q**6 * G[4][1]
assert A == q**10 and A * C == s * s and B == 3 * s + 2 * q**4 * G[5][1]

print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={q}",
    "value": f"gamma=({A},{B},{C}); B^2-4AC={D}",
    "construction": (
        f"Over the integers modulo {q}, take all nonzero vectors of length 5 "
        "whose first nonzero coordinate is 1. A subset is independent exactly "
        "when its vectors are linearly independent over this field."
    ),
}))
