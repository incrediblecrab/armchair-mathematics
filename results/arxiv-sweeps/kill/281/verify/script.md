```python
import json

from sympy import Matrix


WITNESS_JSON = """
{
  "named_all_d_example": {
    "a": 7, "b": 5, "c": 6, "d": 1,
    "integer_eigenvalue_multiplicities": [[-2, 11], [0, 5]],
    "noninteger_eigenvalue_count": 3,
    "quotient_charpoly_descending": [1, -22, -168, 1440]
  },
  "cubic_equality_obstruction": {
    "four_required_zeros_on_a_eq_c_eq_1": [
      {"a": 1, "b": 3, "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-4, 1], [0, 4], [4, 1]], "noninteger_eigenvalue_count": 0},
      {"a": 1, "b": 8, "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-6, 1], [0, 9], [6, 1]], "noninteger_eigenvalue_count": 0},
      {"a": 1, "b": 15, "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-8, 1], [0, 16], [8, 1]], "noninteger_eigenvalue_count": 0},
      {"a": 1, "b": 24, "c": 1, "d": 1, "integer_eigenvalue_multiplicities": [[-10, 1], [0, 25], [10, 1]], "noninteger_eigenvalue_count": 0}
    ],
    "required_nonzero_on_same_line": {
      "a": 1, "b": 1, "c": 1, "d": 1,
      "integer_eigenvalue_multiplicities": [[0, 2]],
      "noninteger_eigenvalue_count": 2
    }
  }
}
"""


def eccentricity_matrix(a, b, c, d):
    word = "0" * a + "1" * b + "0" * c + "1" * d
    n = len(word)
    dist = [[n] * n for _ in word]  # n exceeds every finite shortest distance.
    for v, bit in enumerate(word):
        dist[v][v] = 0
        if bit == "1":
            for u in range(v):
                dist[u][v] = dist[v][u] = 1

    for k in range(n):
        for row in dist:
            for v in range(n):
                row[v] = min(row[v], row[k] + dist[k][v])

    ecc = [max(row) for row in dist]
    return Matrix([
        [s if s == max(ecc[u], ecc[v]) else 0 for v, s in enumerate(row)]
        for u, row in enumerate(dist)
    ])


def integer_spectrum(poly):
    # Exact ground roots include every integer root with algebraic multiplicity.
    roots = sorted(
        [int(r), int(m)] for r, m in poly.ground_roots().items() if r.is_integer
    )
    return roots, int(poly.degree()) - sum(m for _, m in roots)


def check(witness):
    named = witness["named_all_d_example"]
    line = witness["cubic_equality_obstruction"]
    zeros = line["four_required_zeros_on_a_eq_c_eq_1"]
    nonzero = line["required_nonzero_on_same_line"]

    counts = []
    for case in [named, *zeros, nonzero]:
        params = tuple(case[key] for key in ("a", "b", "c", "d"))
        if any(type(x) is not int or x < 1 for x in params):
            return False, "A witness entry does not have positive integer parameters."

        a, b, c, d = params
        roots, other = integer_spectrum(eccentricity_matrix(a, b, c, d).charpoly())
        if (roots != sorted(case["integer_eigenvalue_multiplicities"])
                or other != case["noninteger_eigenvalue_count"]):
            return False, f"The reported spectrum for {params} disagrees with the eccentricity matrix."

        qpoly = Matrix([
            [2 * (a - 1), 0, 2 * c],
            [0, 0, 2 * c],
            [2 * a, 2 * b, 2 * (c - 1)],
        ]).charpoly()
        if "quotient_charpoly_descending" in case:
            if list(map(int, qpoly.all_coeffs())) != case["quotient_charpoly_descending"]:
                return False, f"The reported quotient characteristic polynomial for {params} is incorrect."

        _, q_other = integer_spectrum(qpoly)
        counts.append((other, q_other))

    named_counts, *zero_counts, nonzero_counts = counts
    if ((named["a"], named["b"], named["c"]) != (7, 5, 6)
            or not all(n > 0 for n in named_counts)):
        return False, "The named entry does not verify the claimed failure at a positive d."

    bs = {case["b"] for case in zeros}
    if not (all(case["a"] == case["c"] == 1 for case in [*zeros, nonzero])
            and len(bs) >= 4 and nonzero["b"] not in bs
            and all(pair == (0, 0) for pair in zero_counts)
            and all(n > 0 for n in nonzero_counts)):
        return False, "The entries do not establish four distinct required roots and a required nonroot on the same line."

    return True, (
        f"On a=c=1 the integral cases b={sorted(bs)} force any defining cubic "
        f"to vanish identically in b despite failure at b={nonzero['b']}; "
        f"(7,5,6) also has {named_counts[0]} noninteger eigenvalues at d={named['d']}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS_JSON))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
