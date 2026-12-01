```python
# Conjecture 5.1. For every integer k ≥ 3 and every rational r ∈ [1, k/2], there exists a k-uniform
# hypergraph F such that
#                                     exk (n, F ) = Θ(nk−r ).
#
# Abstract:
# For a fixed k-uniform hypergraph F , let exk (n, F ) denote the maximum number of edges in
# an F -free k-uniform hypergraph on n vertices.
#
# Section 1:
# A k-uniform hypergraph, or k-graph, is a pair H = (V (H), E(H)) in which E(H) is a set of
# k-element subsets of V (H). The degree dH (v) of a vertex v is the number of edges containing v. For
# k-graphs F and H, a copy of F in H is an injective map f : V (F ) → V (H) such that f (e) ∈ E(H)
# for every e ∈ E(F ). A k-graph H is F -free if it contains no copy of F , and
#
#                         exk (n, F ) = max{e(H) : |V (H)| = n, H is F -free}.
#
# Section 4:
# If F has no edges, then every k-graph on at least |V (F )| vertices contains a copy of F , so
# exk (n, F ) = 0. If F has exactly one edge, then for n ≥ |V (F )| an F -free k-graph has no edges, so
# again exk (n, F ) = 0.

import json
from fractions import Fraction
from itertools import combinations, product


PAPER_STATEMENT = (
    "Conjecture 5.1. For every integer k ≥ 3 and every rational r ∈ [1, k/2], there exists a k-uniform\n"
    "hypergraph F such that\n"
    "                                    exk (n, F ) = Θ(nk−r )."
)

WITNESS = json.loads('''{
    "k": 3,
    "r": [3, 2],
    "host_rule": "For every integer m>=1 use {0,1,2} x Z/mZ, with edges {(0,i),(1,j),(2,a*i+b*j mod m)} for all residues i,j.",
    "star_ab": [0, 0],
    "linear_ab": [1, 1]
}''')

HOST_RULE = (
    "For every integer m>=1 use {0,1,2} x Z/mZ, with edges "
    "{(0,i),(1,j),(2,a*i+b*j mod m)} for all residues i,j."
)


def host_certificates(ab):
    a, b = ab
    # Symbolic edge for arbitrary m,i,j: row h=(u,v) contributes the vertex
    # (h, (u*i+v*j) mod m), where h is the row index. All 3m vertices exist.
    rows = ((1, 0), (0, 1), (a, b))
    minors = {abs(u*y - v*x) for (u, v), (x, y) in combinations(rows, 2)}

    # A determinant of ±1 gives an integer inverse, valid modulo EVERY m.
    # One such pair of parts distinguishes all m² edges. If every pair does,
    # distinct edges share at most one vertex. A zero row gives a common vertex.
    dense_centered = 1 in minors and (0, 0) in rows
    dense_linear = minors == {1}
    return dense_centered, dense_linear


def sunflower_linear_bound():
    # Suppose F has t >= 1 edges sharing a center, with disjoint pairs off
    # the center. For n >= |V(F)|, any copy of these edges extends over the
    # isolates. Thus in an F-free H, every vertex link has matching size < t.
    # In each link take a maximal matching: its endpoints meet every link
    # edge, and number at most D = 2(t-1). Point the link's vertex to them.
    #
    # Inside each host triple, each vertex now points to at least one of the
    # other two. Enumerate all ways f to select one such neighbor per vertex.
    # If each selection contains a path visiting all three, every edge is the
    # vertex set of a directed two-step walk. There are at most n*D² walks.
    triple = range(3)
    choices = [[y for y in triple if y != x] for x in triple]
    return all(
        any(len({x, f[x], f[f[x]]}) == 3 for x in triple)
        for f in product(*choices)
    )


def decide(w):
    k = w["k"]
    r = Fraction(*w["r"])
    if type(k) is not int or k < 3 or not 1 <= r <= Fraction(k, 2):
        return False, "The parameters are outside the quantified range."
    if w["host_rule"] != HOST_RULE:
        raise ValueError("Unrecognized host rule")
    if k != 3:
        return False, "The specified hosts have triples rather than edges of the required size."

    s = k - r
    facts = [host_certificates(w[key]) for key in ("star_ab", "linear_ab")]
    has_centered = any(centered for centered, _ in facts)
    has_linear = any(linear for _, linear in facts)

    # For s=p/q, (m²/(3m)^s)^q = m^(2q-p)/3^p, unbounded exactly when s<2.
    # Hence an F with ex_3(n,F)=O(n^s) must embed in each dense family for
    # all sufficiently large m. For F with edges, injectivity pulls the common
    # vertex back to a common vertex of F, and preserves pair intersections.
    # Together these force the edges off that vertex to be disjoint pairs.
    if not (s < 2 and has_centered and has_linear):
        return False, "The hosts do not establish both obstructions above the target exponent."
    if not (s > 1 and sunflower_linear_bound()):
        return False, "The link bound does not exclude the target order for the remaining graphs."

    return True, (
        f"At k={k}, r={r}, both hosts have m² edges on 3m vertices, so any candidate F "
        "with edges must embed in both and hence has a common vertex with disjoint petals. "
        "For t petals the link-matching bound gives at most 4(t−1)²n edges in an F-free "
        f"host for n ≥ |V(F)|, while edgeless F gives zero; neither has order n^({s})."
    )


if __name__ == "__main__":
    refutes, reason = decide(WITNESS)
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
