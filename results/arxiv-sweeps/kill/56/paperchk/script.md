```python
# Binnan Tu, “Unimodular Defect and Antipodal Lattice Points of Smooth Reflexive
# Polytopes,” end of §8.4:
#
# Let B be a transversal contained in a facet G, with |B| = k, and let R = G \ B. Writing
# vertices in the basis G and keeping only the B-coordinates defines a projection π : N → Zᵏ with
# kernel ZR, and for good vertices y₁, . . . , yₖ one has
#           det(π(y₁), . . . , π(yₖ)) = ± det(y₁, . . . , yₖ, R) ∈ {0, ±1},
# because R consists of good vertices. So the images of the good vertices form a unimodular set
# in Zᵏ. If Y is a set of k − 1 good vertices such that R ∪ Y is a ridge, then R ∪ Y is flat if and
# only if all maximal minors of the (k − 1) × k matrix with rows π(y), y ∈ Y, lie in {0, ±1}. For
# k = 2 this is the condition |a| ≤ 1 or |b| ≤ 1 of Proposition 5.4, which we derived from a single
# determinant; for k ≥ 3 we do not know whether a suitable Y always exists.
#
# §1.1:
# Let N ≅ Zⁿ be a lattice, M = Hom(N, Z) its dual lattice, and ⟨·, ·⟩ : NR × MR → R the
# pairing, where NR = N ⊗Z R and MR = M ⊗Z R. A smooth Fano polytope is a full-dimensional
# lattice polytope Q ⊂ NR with the origin in its interior such that the vertices of every facet of Q
# form a Z-basis of N.
#
# §2:
# Throughout, Q ⊂ NR is a smooth Fano polytope of dimension n ≥ 2 with vertex set V, and
# P = Q∗. We identify facets and ridges with their vertex sets; they contain n and n − 1 vertices,
# respectively.
#
# §1.3:
# A finite set S ⊂ N is called unimodular if det(s₁, . . . , sₙ) ∈ {0, ±1}
# for all s₁, . . . , sₙ ∈ S; the determinant is computed in a Z-basis of N and is well defined up to
# sign.
# Definition 1.2 (Unimodular defect). Let S ⊂ N be finite. A transversal of S is a subset B ⊆ S
# such that S \ B is unimodular. The unimodular defect of S is
#                     ud(S) = min{|B| : B is a transversal of S}.
#
# Every superset of a transversal is again a transversal; in particular, if S is unimodular, every
# subset of S is a transversal. A transversal is called minimal if it has the smallest possible number
# of elements, ud(S), and inclusion-minimal if no proper subset is a transversal.
#
# §3:
# Once a transversal B is fixed, we call its elements bad and the elements
# of S \ B good.
#
# §1.4:
# A ridge of Q is a face of codimension two; since the facets of Q are simplices,
# a ridge is spanned by n − 1 vertices of a facet, and we identify it with this set of vertices. For
# W = {w₁, . . . , wₙ₋₁}, write det(v, W) = det(v, w₁, . . . , wₙ₋₁) in a fixed lattice basis of N; its
# absolute value is independent of this basis and the ordering of W. We call a ridge W flat if
# | det(v, W)| ≤ 1 for every vertex v of Q.

import json
from itertools import combinations


PAPER_STATEMENT = " ".join(r"""
Let B be a transversal contained in a facet G, with |B| = k, and let R = G \ B. Writing
vertices in the basis G and keeping only the B-coordinates defines a projection π : N → Zᵏ with
kernel ZR, and for good vertices y₁, . . . , yₖ one has
det(π(y₁), . . . , π(yₖ)) = ± det(y₁, . . . , yₖ, R) ∈ {0, ±1},
because R consists of good vertices. So the images of the good vertices form a unimodular set
in Zᵏ. If Y is a set of k − 1 good vertices such that R ∪ Y is a ridge, then R ∪ Y is flat if and
only if all maximal minors of the (k − 1) × k matrix with rows π(y), y ∈ Y, lie in {0, ±1}. For
k = 2 this is the condition |a| ≤ 1 or |b| ≤ 1 of Proposition 5.4, which we derived from a single
determinant; for k ≥ 3 we do not know whether a suitable Y always exists.
""".split())

WITNESS = r"""
{"n": 3, "k": 3, "vertices": [[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, -1, -1]],
 "G": [[1, 0, 0], [0, 1, 0], [0, 0, 1]], "B": [[1, 0, 0], [0, 1, 0], [0, 0, 1]]}
"""


def det(rows):
    if not rows:
        return 1
    return sum(
        (-1)**j * a * det(tuple(row[:j] + row[j + 1:] for row in rows[1:]))
        for j, a in enumerate(rows[0]) if a
    )


def smooth_fano_facets(V, n):
    facets = set()
    for seed in combinations(V, n):
        # det(f₁-p, ..., fₙ-p) gives the signed side of the affine span.
        sides = {
            p: det(tuple(tuple(a - b for a, b in zip(f, p)) for f in seed))
            for p in V
        }
        lo, hi = min(sides.values()), max(sides.values())
        if lo == hi or lo < 0 < hi:
            continue

        face = frozenset(v for v in V if sides[v] == 0)
        d = det(seed)
        # Here one extreme is zero. At the origin the signed side is d,
        # which must have the strict sign of the nonzero extreme.
        if len(face) != n or abs(d) != 1 or d * (lo + hi) <= 0:
            return set()
        facets.add(face)

    # A supporting seed with a point strictly off its plane certifies full
    # dimension. Every listed point must occur on a verified simplex facet.
    return facets if frozenset().union(*facets) == V else set()


def decide(data):
    n, k = data["n"], data["k"]
    if type(n) is not int or n < 2 or type(k) is not int or k < 3:
        return False, "The dimensions do not satisfy n ≥ 2 and k ≥ 3."

    groups = [tuple(map(tuple, data[name])) for name in ("vertices", "G", "B")]
    if any(len(v) != n or any(type(c) is not int for c in v)
           for group in groups for v in group):
        return False, "The supplied vectors are not all lattice vectors of dimension n."
    V, G, B = map(frozenset, groups)

    facets = smooth_fano_facets(V, n)
    if not facets:
        return False, "The listed points are not the vertex set of a smooth Fano polytope of dimension n."
    if G not in facets or not B <= G or len(B) != k:
        return False, "G must be a facet containing B, with |B| = k."

    good = V - B
    if any(abs(det(rows)) > 1 for rows in combinations(good, n)):
        return False, "The complement of B is not unimodular, so B is not a transversal."
    if len(good) < k - 1:
        return True, (
            "B is a transversal contained in a facet of the smooth Fano polytope; "
            "the question does not require it to be minimal. "
            f"Since |V \\ B| = {len(good)} < {k - 1} = k − 1, no such set Y exists."
        )

    R = G - B
    ridges = {facet - {v} for facet in facets for v in facet}
    for Y in combinations(good, k - 1):
        W = R.union(Y)
        if W in ridges and all(abs(det((v,) + tuple(W))) <= 1 for v in V):
            return False, "A set Y of k − 1 good vertices gives a flat ridge R ∪ Y."
    return True, "The hypotheses hold, but no set of k − 1 good vertices gives a flat ridge R ∪ Y."


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
