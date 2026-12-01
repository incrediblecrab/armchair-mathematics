```python
# Conjecture 13.6. For m = 2 connected threshold graphs, ε-integrality (equivalently, integrality of
# the 3 × 3 quotient matrix on blocks S1 , T1 , S2 remaining after Theorem 13.5’s reduction) is governed
# by a single cubic Diophantine condition on (s1 , t1 , s2 ), satisfied by infinitely many triples — e.g.
# computationally, (s1 , t1 , s2 ) = (7, 5, 6) is a verified solution, with t2 ≥ 1 arbitrary.
#
# Section 1:
# “A threshold graph is a finite simple graph that can be built from a single vertex by repeatedly
# performing one of two operations: adding a new isolated vertex (adjacent to nothing already present),
# or adding a new dominating vertex (adjacent to everything already present).”
#
# Section 2 (displayed sum written inline):
# “Throughout, G is a connected threshold graph on n vertices with creation sequence grouped into
# maximal runs
#                  b = 0s1 1t1 0s2 1t2 · · · 0sm 1tm , si , ti ≥ 1, ∑_{i=1}^m (si + ti ) = n,
# with m the number of dominating runs (equivalently isolated runs).”
#
# Section 1.3:
# “The same 2m-class partition is equitable for
# every matrix considered here (adjacency, Laplacian, signless Laplacian, distance-type, Seidel,
# eccentricity, normalized), because row sums into each class depend only on the class of the
# source vertex.”
#
# Section 7, equation (1): “D(G) = 2(J − I) − A(G)”
# Section 8:
# “The eccentricity matrix ε(G) is obtained from the distance matrix D(G) by retaining, in each row
# and each column, only the entries equal to the eccentricity of the corresponding vertex pair (the
# largest distance achieved), and setting all other entries to zero;”
# Proof of Theorem 13.4:
# “An eccentricity-matrix entry ε(u, v) is nonzero only when D(u, v) = max(ecc(u), ecc(v)):”
#
# Section 13:
# “A graph matrix M (G) is integral if every eigenvalue of M (G) is an integer.”
#
# “Theorem 13.5. Let G be a connected threshold graph with m ≥ 1 blocks and last (necessarily
# dominating) block Tm of size tm . Then every vertex outside Tm has eccentricity 2, every vertex
# in Tm has eccentricity 1, and consequently ε(G) splits as a direct sum: Tm contributes exactly the
# eigenvalues tm − 1 (multiplicity 1) and −1 (multiplicity tm − 1), completely independently of the rest
# of the graph, and the remaining n − tm eigenvalues depend only on the first 2m − 1 blocks, not on
# tm . In particular, ε(G)-integrality is independent of the size of the last block.”

import json

from sympy import Matrix


PAPER_STATEMENT = """Conjecture 13.6. For m = 2 connected threshold graphs, ε-integrality (equivalently, integrality of
the 3 × 3 quotient matrix on blocks S1 , T1 , S2 remaining after Theorem 13.5’s reduction) is governed
by a single cubic Diophantine condition on (s1 , t1 , s2 ), satisfied by infinitely many triples — e.g.
computationally, (s1 , t1 , s2 ) = (7, 5, 6) is a verified solution, with t2 ≥ 1 arbitrary."""

WITNESS = json.loads("""{
  "named_all_d_example": {
    "a": 7, "b": 5, "c": 6, "d": 1,
    "integer_eigenvalue_multiplicities": [[-2, 11], [0, 5]],
    "noninteger_eigenvalue_count": 3,
    "quotient_charpoly_descending": [1, -22, -168, 1440]
  },
  "cubic_equality_obstruction": {
    "four_required_zeros_on_a_eq_c_eq_1": [
      {"a": 1, "b": 3,  "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-4, 1], [0, 4], [4, 1]],   "noninteger_eigenvalue_count": 0},
      {"a": 1, "b": 8,  "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-6, 1], [0, 9], [6, 1]],   "noninteger_eigenvalue_count": 0},
      {"a": 1, "b": 15, "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-8, 1], [0, 16], [8, 1]],  "noninteger_eigenvalue_count": 0},
      {"a": 1, "b": 24, "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-10, 1], [0, 25], [10, 1]], "noninteger_eigenvalue_count": 0}
    ],
    "required_nonzero_on_same_line": {
      "a": 1, "b": 1, "c": 1, "d": 1,
      "integer_eigenvalue_multiplicities": [[0, 2]], "noninteger_eigenvalue_count": 2
    }
  }
}""")


def reconstruct(record):
    a, b, c, d = (record[k] for k in "abcd")
    bits = [0] * a + [1] * b + [0] * c + [1] * d
    n = len(bits)

    # The later bit decides adjacency. The last vertex joins every nonedge
    # by a path of length two, so these are exact shortest-path distances.
    distance = [
        [0 if i == j else 2 - bits[max(i, j)] for j in range(n)]
        for i in range(n)
    ]
    ecc = list(map(max, distance))
    E = Matrix([
        [v if v == max(ecc[i], ecc[j]) else 0 for j, v in enumerate(row)]
        for i, row in enumerate(distance)
    ])

    runs = (range(a), range(a, a + b), range(a + b, a + b + c))
    P = Matrix([[int(i in run) for run in runs] for i in range(n)])
    row_sums = E * P
    Q = row_sums.extract([r.start for r in runs], [0, 1, 2])
    if row_sums != P * Q:
        raise ArithmeticError("The reconstructed matrix does not preserve the reduced run space.")

    # For a monic polynomial over Z, the rational roots are exactly the
    # integer roots. ground_roots computes them with algebraic multiplicity.
    roots = E.charpoly().ground_roots()
    multiplicities = sorted([int(r), int(m)] for r, m in roots.items())
    return {
        "integer_eigenvalue_multiplicities": multiplicities,
        "noninteger_eigenvalue_count": n - sum(m for _, m in multiplicities),
        "quotient_charpoly_descending": [int(v) for v in Q.charpoly().all_coeffs()],
    }


def decide(witness):
    named = witness["named_all_d_example"]
    line = witness["cubic_equality_obstruction"]
    zeros = line["four_required_zeros_on_a_eq_c_eq_1"]
    other = line["required_nonzero_on_same_line"]
    records = [named, *zeros, other]

    # Positive lengths give four maximal alternating runs, hence m = 2;
    # the nonempty final dominating run guarantees connectedness.
    if not all(type(r.get(k)) is int and r[k] >= 1 for r in records for k in "abcd"):
        return False, "A supplied run length is not a positive integer, as the four-run hypothesis requires."

    measured = [reconstruct(r) for r in records]
    sizes = tuple(named[k] for k in "abcd")
    noninteger = measured[0]["noninteger_eigenvalue_count"]
    refutes = sizes[:3] == (7, 5, 6) and noninteger > 0
    if refutes:
        n = sum(sizes)
        reason = (
            f"At (s1, t1, s2, t2) = {sizes}, only {n - noninteger} of the {n} "
            f"eccentricity eigenvalues are integers, contradicting the claimed solution at t2 = {sizes[3]}."
        )
    else:
        reason = "The reconstructed named graph does not contradict the stated example."

    integral_b = {
        r["b"] for r, result in zip(zeros, measured[1:-1])
        if r["a"] == r["c"] == 1 and result["noninteger_eigenvalue_count"] == 0
    }
    line_obstruction = (
        len(integral_b) >= 4 and other["a"] == other["c"] == 1
        and other["b"] not in integral_b and measured[-1]["noninteger_eigenvalue_count"] > 0
    )
    if any(r[k] != v for r, result in zip(records, measured) for k, v in result.items() if k in r):
        reason += " At least one supplied spectral annotation disagrees with the exact reconstruction."
    elif line_obstruction:
        reason += (
            " Four distinct zeros force a cubic restricted to (1,b,1) to vanish identically, "
            "so the nonintegral point rules out a cubic equality in the run sizes alone, "
            "not a condition with auxiliary integers."
        )
    return refutes, reason


if __name__ == "__main__":
    refutes, reason = decide(WITNESS)
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
