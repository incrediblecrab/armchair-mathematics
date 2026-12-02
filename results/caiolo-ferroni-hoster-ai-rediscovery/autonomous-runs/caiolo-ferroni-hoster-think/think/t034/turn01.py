import json
from functools import lru_cache
from itertools import combinations
from math import comb

q = 256
n = q**4
construction = (
    "Let k=GF(q), K=GF(q^4), and V=K x K over k. Let N be the direct "
    "sum of the projective matroid on all one-dimensional k-subspaces of V "
    "and the free matroid on distinct new points e_c indexed by c in K. "
    "For every a,b,d,c in K, form the block consisting of e_c and all "
    "k-spans of (z, a*z + b*z^q + d*z^(q^2) + c*z^(q^3)) for nonzero z "
    "in K. The independent sets of M are the N-independent sets of size "
    "at most 4 and the N-independent 5-sets contained in no block."
)

# Each block is an N-flat. For distinct blocks with the same c, the
# difference polynomial has at most q^2 roots, so their graphs intersect
# in dimension at most 2; they also share e_c. For different c the bound
# is dimension 3, with no shared free point. Thus block intersections
# have N-rank at most 3.
#
# Consequently an independent 4-set I has exactly one forbidden flat for
# augmentation: its block if it lies in one, otherwise its N-closure.
# No independent 5-set lies in that flat. This proves augmentation;
# below size 4 it is inherited from N. Five free points witness rank 5.

@lru_cache(None)
def gaussian(v, i):
    if i == 0 or i == v:
        return 1
    return gaussian(v - 1, i - 1) + q**i * gaussian(v - 1, i)


@lru_cache(None)
def chains(v, s, ranks):
    """Flags of the specified ranks in Sub(k^v) times a Boolean s-lattice."""
    if not ranks:
        return 1
    r = ranks[-1]
    return sum(
        gaussian(v, r - j) * comb(s, j) * chains(r - j, j, ranks[:-1])
        for j in range(max(0, r - v), min(s, r) + 1)
    )


# Before merging, a coatom consists of a (4-j)-space and j free points.
# Each block replaces one graph 4-space and all its 3-spaces paired
# with e_c. No removed coatom is counted twice. Ranks 1,2,3 do not change.
coatoms = {
    (4 - j, j): gaussian(8, 4 - j) * comb(n, j) for j in range(5)
}
blocks = n**4
coatoms[4, 0] -= blocks
coatoms[3, 1] -= blocks * gaussian(4, 3)
coatoms[4, 1] = blocks
assert all(m >= 0 for m in coatoms.values())

# The surviving ordinary multiplicities for j=0,...,4 have orders
# q^15, q^17, q^20, q^19, q^16. Each of the q^16 merged coatoms has
# order q^6 full interior flags but only order q^5 two-rank interior
# flags. Each j=2 coatom has exactly 2q+4 rank-two flats.
@lru_cache(None)
def flag_f(ranks):
    if ranks and ranks[-1] == 4:
        return sum(
            m * chains(v, s, ranks[:-1]) for (v, s), m in coatoms.items()
        )
    return chains(8, n, ranks)


def beta(ranks):
    return sum(
        (-1)**(len(ranks) - k) * flag_f(sub)
        for k in range(len(ranks) + 1)
        for sub in combinations(ranks, k)
    )


# Theorem 4.9: omit a stable subset of {1,2,3} from the descent ranks.
R = (1, 2, 3, 4)
A = beta(R)
B = sum(beta(tuple(r for r in R if r != i)) for i in (1, 2, 3))
C = beta((2, 4))
assert min(A, B, C) > 0
discriminant = B*B - 4*A*C

print(json.dumps({
    "violates": discriminant < 0,
    "parameters": f"rank=5, q={q}, [K:k]=4",
    "value": str(discriminant),
    "construction": construction,
}))
