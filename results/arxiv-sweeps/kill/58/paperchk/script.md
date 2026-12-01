```python
# Conjecture 13.9 (Master-identity criterion). A graph matrix M (G) is both always-integral and
# spectrally determining for threshold graphs if and only if M (G) is an affine function of L(G) and
# J alone (i.e. M (G) = αL(G) + βJ + γI for scalars α, β, γ, as is the case for L itself and, via
# Proposition 7.3, for DL ).
#
# Section 1:
# A threshold graph is a finite simple graph that can be built from a single vertex by repeatedly per-
# forming one of two operations: adding a new isolated vertex (adjacent to nothing already present),
# or adding a new dominating vertex (adjacent to everything already present). The resulting sequence
# of choices, written as a binary string b1 b2 b3 · · · bn ∈ {0, 1}n−1 (vertex i isolated if bi = 0, dominating
# if bi = 1), is called the creation sequence of the graph, and completely determines it up to the
# labeling of vertices [21].
#
# Section 2:
# Throughout, G is a connected threshold graph on n vertices with creation sequence grouped into
# maximal runs                                                      Pm
#                  b = 0s1 1t1 0s2 1t2 · · · 0sm 1tm , si , ti ≥ 1,  i=1 (si + ti ) = n,
# with m the number of dominating runs (equivalently isolated runs). We write A(G) for the adjacency
# matrix, Deg(G) for the diagonal degree matrix, L(G) = Deg(G) − A(G) for the Laplacian,
#
# Section 7.2:
# Proposition 7.3 (Master identity). For any graph G of diameter at most 2 on n vertices,
#                                      DL (G) = 2nI − 2J − L(G).
#
# Section 12:
# A recurring theme across every matrix surveyed above is the question of whether threshold graphs
# are determined by their spectrum — whether non-isomorphic threshold graphs can share the same
# spectrum for a given matrix.
#
# Section 13:
# A graph matrix M (G) is integral if every eigenvalue of M (G) is an integer.

import json

PAPER_STATEMENT = """Conjecture 13.9 (Master-identity criterion). A graph matrix M (G) is both always-integral and
spectrally determining for threshold graphs if and only if M (G) is an affine function of L(G) and
J alone (i.e. M (G) = αL(G) + βJ + γI for scalars α, β, γ, as is the case for L itself and, via
Proposition 7.3, for DL )."""

WITNESS = """{"rule": "M(G) = I for every G", "alpha": 0, "beta": 0, "gamma": 1, "n": 3, "addition_bits_after_seed": [[0, 1], [1, 1]], "degree_multisets": [[1, 1, 2], [2, 2, 2]], "common_eigenvalue_multiset": [1, 1, 1]}"""


def decide(w):
    a, b, c = w["alpha"], w["beta"], w["gamma"]
    # This coefficient check proves the identity for every order, not just
    # for the two graphs: the L and J terms vanish and the I term is I.
    if w["rule"] != "M(G) = I for every G" or (a, b, c) != (0, 0, 1):
        return False, "The witness does not certify the stated identity rule globally."

    n = w["n"]
    sequences = w["addition_bits_after_seed"]
    if n < 2 or len(sequences) != 2:
        return False, "The witness does not supply a pair of graphs under the run convention."

    vertices = range(n)
    identity = [[int(i == j) for j in vertices] for i in vertices]
    degrees, spectra = [], []

    for bits in sequences:
        if len(bits) != n - 1 or any(bit not in (0, 1) for bit in bits):
            return False, "A sequence does not encode the required additions after the seed."
        # The last vertex is either isolated or adjacent to every other vertex.
        if bits[-1] != 1:
            return False, "A reconstructed threshold graph is disconnected."

        adjacency = [[0]]
        for bit in bits:
            for row in adjacency:
                row.append(bit)
            adjacency.append([bit] * len(adjacency) + [0])

        d = [sum(row) for row in adjacency]
        degrees.append(sorted(d))
        laplacian = [[(d[i] if i == j else 0) - adjacency[i][j]
                      for j in vertices] for i in vertices]
        # J has entry 1 at every position.
        matrix = [[a * laplacian[i][j] + b + c * identity[i][j]
                   for j in vertices] for i in vertices]
        if matrix != identity:
            return False, "The affine matrix disagrees with the rule on a reconstructed graph."

        # For a diagonal matrix the diagonal is the full spectrum, with multiplicity.
        spectra.append(sorted(matrix[i][i] for i in vertices))

    if degrees != [sorted(ds) for ds in w["degree_multisets"]]:
        return False, "The claimed degree multisets disagree with the reconstructed graphs."
    if degrees[0] == degrees[1]:
        return False, "The claimed degree distinction does not hold."
    if spectra != [sorted(w["common_eigenvalue_multiset"])] * 2:
        return False, "The two exact spectra do not both equal the claimed multiset."

    return True, (
        "For every graph, 0L(G) + 0J + 1I = I, so the rule is affine and always-integral. "
        f"The connected threshold graphs have different degree multisets {degrees[0]} and "
        f"{degrees[1]} but the same M-spectrum {spectra[0]}, so M does not determine them "
        "up to isomorphism."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
