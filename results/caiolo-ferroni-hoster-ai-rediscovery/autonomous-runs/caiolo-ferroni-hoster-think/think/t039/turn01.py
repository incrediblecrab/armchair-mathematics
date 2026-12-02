import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod

q = 65537  # prime
N = q**4 + q**3 + q**2 + q + 1  # points of PG(4,q)


@lru_cache(None)
def gaussian(n, k):
    return (prod(q**(n-i) - 1 for i in range(k))
            // prod(q**(k-i) - 1 for i in range(k)))


def flag_count(ranks, m):
    # Every subspace of dimension >= 2 is spanned by retained points:
    # each of its lines contains two. Only the rank-one choice changes.
    count, prev = 1, 0
    for j in ranks:
        count *= m if j == 1 else gaussian(5 - prev, j - prev)
        prev = j
    return count


def beta(ranks, m):
    s = len(ranks)
    return sum((-1)**(s-k) * flag_count(T, m)
               for k in range(s + 1) for T in combinations(ranks, k))


def gamma(m):
    # Theorem 4.9: complements of stable subsets of {1,2,3} in {1,2,3,4}.
    return (beta((1, 2, 3, 4), m),
            sum(beta(T, m) for T in ((2, 3, 4), (1, 3, 4), (1, 2, 4))),
            beta((2, 4), m))


# Simplifying those flag counts gives (a,b,c) = (A*h, C*h+K, E),
# where h = m-L. Thus b^2/(4ac) decreases up to h=K/C and then
# increases. Its continuous minimum is C*K/(A*E).
L = (q + 1) * (q*q + 1)
A = q**6
C = q*q * (q + 1) * (2*q*q + q + 1)
K = q**3 * (L*L - q*q - 1)
E = (q*L)**2
assert C*K > 2*A*E

# Keep the union of the five coordinate hyperplanes. A line not contained
# in any of them meets them in at least two distinct points, since there
# is no point common to all five. Any number of the remaining points can
# now be added without losing the two-points-per-line property.
mandatory = N - (q - 1)**4
m0 = L + K // C
assert mandatory <= m0 < m0 + 1 <= N

candidates = []
for m in (m0, m0 + 1):
    a, b, c = gamma(m)
    assert (a, b, c) == (A*(m-L), C*(m-L) + K, E)
    candidates.append((Fraction(b*b, 4*a*c), m, a, b, c))

ratio, m, a, b, c = min(candidates)
disc = b*b - 4*a*c
print(json.dumps({
    "violates": disc < 0,
    "parameters": f"rank=5, q={q}, retained_points={m}",
    "value": f"gamma=[{a},{b},{c}]; b^2-4ac={disc}; b^2/(4ac)={ratio}",
    "construction": (
        f"Use the vector matroid over F_{q} of the following projective "
        "points in dimension 5, each represented with first nonzero "
        "coordinate 1. Keep all points having a zero coordinate. Then add "
        f"the first {m - mandatory} vectors (1,u,v,w,z) in lexicographic "
        f"order on (u,v,w,z), with entries in 1,...,{q-1}."
    )
}))
