import json
from fractions import Fraction
from itertools import combinations

from sympy import Poly, symbols


def gamma(q, m):
    # Gaussian binomials: G[n][k] counts k-dimensional vector subspaces.
    G = [[1]]
    for n in range(1, 5):
        row = G[-1]
        G.append([1] + [row[k - 1] + q**k * row[k] for k in range(1, n)] + [1])

    # A rank-j flat spans an affine d-flat, d=j-1. Horizontal d-flats
    # occur in the m retained slices: m*q^(3-d)*G[3][d] choices.
    # Every transverse d-flat is spanned, since two slices suffice.
    # For d>=1 there are q^(2*(4-d))*G[3][d-1] transverse d-flats:
    # choose its horizontal direction, its transverse slope, and its coset.
    w = G[3][1]
    flats = [0, m*q**3, q**6 + m*q**2*w, (q**4 + m*q)*w, q**2*w + m]

    def flags(ranks):
        if not ranks:
            return 1
        count = flats[ranks[0]]
        for i, j in zip(ranks, ranks[1:]):
            # Every ambient superspace of a spanned flat is spanned:
            # it is either transverse or lies in the same retained slice.
            count *= G[5 - i][j - i]
        return count

    def beta(ranks):
        return sum(
            (-1)**(len(ranks) - k) * flags(subset)
            for k in range(len(ranks) + 1)
            for subset in combinations(ranks, k)
        )

    ranks = (1, 2, 3, 4)
    A = beta(ranks)
    B = sum(beta(tuple(j for j in ranks if j != i)) for i in (1, 2, 3))
    C = beta((2, 4))
    return A, B, C


# Exact family-wide certificate: expand the discriminant in q-2 and m-2.
u, v = symbols("u v")
a, b, c = gamma(Poly(u + 2, u, v), Poly(v + 2, u, v))
D = b*b - 4*a*c
assert D.nth(0, 0) > 0 and all(k >= 0 for k in D.coeffs())

q = 65537
m = (q + 1) // 2
A, B, C = gamma(q, m)
delta = B*B - 4*A*C
assert delta == D.eval({u: q - 2, v: m - 2})

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"q={q}, m={m}, rank=5",
    "value": f"B^2-4AC={delta}; 4AC/B^2={Fraction(4*A*C, B*B)}",
    "construction": (
        f"Vector matroid over F_{q} with one column (1,t,a,b,c) for each "
        f"integer 0 <= t < {m} and each (a,b,c) in F_{q}^3."
    ),
}))
