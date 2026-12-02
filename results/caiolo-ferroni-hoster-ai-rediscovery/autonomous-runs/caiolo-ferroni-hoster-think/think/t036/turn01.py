import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, expand, symbols

q, m = symbols("q m")
K = q**2 + q + 1

# A nonempty flat is the intersection with an affine subspace. A subspace
# transverse to the slices is spanned by its intersection because m >= 2.
# A subspace parallel to the slices is present exactly in a selected slice.
# For dimension d >= 1, the transverse count is q^(2*(4-d))*[3 choose d-1]_q;
# the within-slice count is m*q^(3-d)*[3 choose d]_q for 0 <= d <= 3.
W = (1, m*q**3, q**6 + m*q**2*K, (q**4 + m*q)*K, q**2*K + m, 1)


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return 1
    return expand(gaussian(n-1, k-1) + q**k * gaussian(n-1, k))


@lru_cache(None)
def flags(mask):
    ranks = [i for i in range(1, 5) if mask & (1 << (i-1))]
    if not ranks:
        return 1
    count = W[ranks[0]]
    # Every superspace of a present nonempty flat is present.
    for i, j in zip(ranks, ranks[1:]):
        count *= gaussian(5-i, j-i)
    return count


def beta(mask):
    return sum((-1)**((mask ^ sub).bit_count()) * flags(sub)
               for sub in range(mask + 1) if (sub & mask) == sub)


# Theorem 4.9: complements of stable subsets of {1,2,3}.
# In particular the unique two-element stable subset leaves ranks {2,4}.
A = expand(beta(0b1111))
B = expand(sum(beta(0b1111 ^ (1 << j)) for j in range(3)))
C = expand(beta(0b1010))

# Family-wide certificate: A < q^6 W[1] and C <= (q^2+q) W[2].
assert expand(A - (m-1)*(q**2-1)*(q**3-1)*(q**4-1)) == 0
assert expand(C - ((q**2+q)*W[2] - W[4] + 1)) == 0

# P*Q is the product of those upper bounds. Certify B >= P+Q
# coefficientwise after shifting to nonnegative variables. Then
# B^2 >= (P+Q)^2 >= 4*P*Q > 4*A*C.
P = q**3 * W[2]
Q = (q**5 + q**4) * W[1]
u, v = symbols("u v")
slack = Poly((B-P-Q).subs({q: 2+u, m: 2+v}), u, v)
assert all(coef >= 0 for coef in slack.coeffs())

p, n = 65537, 32768
a, b, c = (int(f.subs({q: p, m: n})) for f in (A, B, C))
disc = b*b - 4*a*c
print(json.dumps({
    "violates": disc < 0,
    "parameters": f"rank=5, q={p}, m={n}",
    "value": f"gamma=({a},{b},{c}); B^2-4AC={disc}; 4AC/B^2={Fraction(4*a*c, b*b)}",
    "construction": (
        f"Vector matroid over F_{p} with one column (1,t,x,y,z)^T for each "
        f"integer 0 <= t < {n} and each (x,y,z) in F_{p}^3."
    ),
}))
