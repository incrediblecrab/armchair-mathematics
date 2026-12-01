```python
# arXiv:2611.28360v1, §5.2:
# “The case p = 2 would yield a particularly pleasant quadratic frontier, see Figure 6.”
#
# “Frontier: 3d2 = (1 − 4d1 )(1 + 2d1 )”
# “Figure 6: One possible conjecture for D∗”
#
# Definition 1.2 (Fractional-decomposition domain). Let D∗ be the set of all pairs (d1 , d2 ) ∈ (0, 1] × [0, 1]
# such that the following holds for every integer n large enough. Let (G, H) be a two-dimensional simplicial
# complex of order n satisfying
#
#     δ(G) ≥ (1 − d1 )n, and ∆₂ᵐⁱˢˢ(H, G) ≤ d2 n.
#
# Then there exists a fractional triangle-decomposition of (G, H), that is a fractional triangle-decomposition
# of G using triangles in H.
#
# §1.3: “Although codegrees in an n-vertex 3-uniform hypergraph are naturally normalized by n−2, throughout
# this paper we normalize the missing codegree by n.”
# “The restriction d1 > 0 in Definition 1.2 is deliberate. There exists no simple n-vertex graph satisfying
# δ(G) ≥ n. The high-dimensional boundary of D∗ is therefore understood as the limit when d1 → 0+ , in
# line with Lee’s definition of the limiting fractional Steiner triple-system threshold (1).”
# “In particular the domain D∗ from Definition 1.2 must be
# contained in (0, 1/4] × [0, 1/3].”
#
# Definition 2.1. A two-dimensional simplicial complex, or 2-complex for short, is a pair (G, H) where G
# is a graph and H ⊆ T (G). The vertices of G, edges of G, and members of H are respectively the 0-, 1-,
# and 2-faces of the complex, and G is its 1-skeleton. The order of (G, H) is |V (G)|.
#
# §1: “Let G be a graph,
# denote by T (G) the set of all triangles in G, and let H ⊆ T (G). An H-decomposition of G is a family of
# triangles from H that partitions E(G). Its fractional analogue is a function ω : H → [0, 1] such that, for
# every edge e ∈ E(G),
#     ∑_{T ∈ H : e ⊆ T} ω(T) = 1.”
#
# §1.2: “where, for every pair of distinct vertices u, v in H,
#     d_H(uv) = |{w ∈ V(H) : uvw ∈ E(H)}|.”
# §1.3: “For every edge e = uv ∈ E(G), we define the missing codegree of uv in H with respect to G as
#     d^{miss}_{H,G}(uv) := |N_G(u) ∩ N_G(v)| − d_H(uv).
# We then obtain the maximum missing-codegree of H with respect to G as
#     ∆₂ᵐⁱˢˢ(H, G) := max{d^{miss}_{H,G}(uv) : uv ∈ E(G)}.”
#
# §2: “We say that an edge-weight function (which we also refer to
# as an edge-weighting) ϕ : E(G) → R is H-covered if every triangle T ∈ H ⊆ T (G) has non-negative total
# weight, that is,
#     ∑_{e ∈ T} ϕ(e) ≥ 0, for all T ∈ H.
# The value of ϕ is
#     |ϕ| := ∑_{e ∈ E(G)} ϕ(e).
# We say that ϕ is totally-negative if |ϕ| < 0.”
# Lemma 2.2 (Farkas’ Lemma applied to K3 -Decompositions). A two-dimensional simplicial complex (G, H)
# does not admit a fractional K3 -decomposition if and only if there exists an H-covered and totally-negative
# edge-weighting of G.

import json
from fractions import Fraction
from itertools import combinations

PAPER_STATEMENT = "Frontier: 3d2 = (1 − 4d1 )(1 + 2d1 )"

WITNESS = """{
  "class_sizes": [1, 3, 3, 3, 3, 3, 3],
  "edges_with_weights": [
    [0, 1, 64], [0, 2, 64], [0, 3, 64], [0, 4, 64], [0, 5, 64], [0, 6, 64],
    [1, 2, 64], [1, 3, -128], [1, 4, 64], [1, 5, -128], [1, 6, 64],
    [2, 3, 64], [2, 4, -128], [2, 5, 64], [2, 6, -128],
    [3, 4, 64], [3, 5, -128], [3, 6, 64],
    [4, 5, 64], [4, 6, -128], [5, 6, 64]
  ],
  "forbidden_types": [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [2, 4, 6]],
  "n": 19, "a": "3/19", "b": "3/19", "total_edge_weight": -576
}"""


def decide(data):
    part = [i for i, size in enumerate(data["class_sizes"]) for _ in range(size)]
    n = len(part)
    between = {(i, j): w for i, j, w in data["edges_with_weights"]}
    forbidden = set(map(tuple, data["forbidden_types"]))
    d1, d2 = Fraction(data["a"]), Fraction(data["b"])

    weight = {}
    degree = [0] * n
    for u, v in combinations(range(n), 2):
        pair = part[u], part[v]
        if pair in between:
            weight[u, v] = between[pair]
            degree[u] += 1
            degree[v] += 1

    missing = dict.fromkeys(weight, 0)
    covered = True
    for u, v, w in combinations(range(n), 3):
        edges = ((u, v), (u, w), (v, w))
        if not all(e in weight for e in edges):
            continue
        if (part[u], part[v], part[w]) in forbidden:
            for e in edges:
                missing[e] += 1
        elif sum(weight[e] for e in edges) < 0:
            covered = False

    delta = min(degree)
    max_missing = max(missing.values())
    total = sum(weight.values())
    if (n, total) != (data["n"], data["total_edge_weight"]):
        return False, "The claimed order or total edge weight disagrees with the reconstruction."
    if not (0 < d1 <= 1 and 0 <= d2 <= 1):
        return False, "The claimed parameters are outside the range of Definition 1.2."

    # Replace each vertex by k independent clones and lift edges and allowed
    # triangles by projection. Each neighbor and each missing third vertex of
    # a fixed edge has k lifts, so n, delta and max_missing all scale by k.
    # Each edge has k^2 lifts; every lifted triangle retains its base weight.
    # Thus these coefficient checks hold for every positive integer k.
    if delta < (1 - d1) * n or max_missing > d2 * n:
        return False, "The reconstructed complex fails a degree bound of Definition 1.2."
    if not covered or total >= 0:
        return False, "The supplied weighting is not both H-covered and totally-negative."

    height = (1 - 4 * d1) * (1 + 2 * d1) / 3
    if not (d1 < Fraction(1, 4) and d2 < height):
        return False, "The obstruction is not strictly below the proposed quadratic frontier."

    # No assumption about membership ON the frontier is needed. By continuity,
    # some point of the curve is strictly northeast of (d1, d2). That point
    # has an open neighborhood excluded by the same witnesses: increasing
    # either parameter only relaxes the corresponding degree bound.
    return True, (
        f"For every positive integer k, the {n}k-vertex blow-up has minimum degree "
        f"{delta}k and maximum missing codegree {max_missing}k, with nonnegative weight "
        f"on every allowed triangle but total edge weight {total}k^2. "
        f"This excludes ({d1}, {d2}) from D∗ strictly below the Figure 6 frontier "
        f"({d2} < {height})."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
