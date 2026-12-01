```python
# arXiv:2611.19473v1, Introduction (mathematical notation transcribed in TeX).
# Dimension convention:
# Let d ≥ 2 be an integer, and let K_{2d} denote the complete graph on 2d vertices.
#
# Let k be a field and let V_d be a d-dimensional vector space over k. Motivated by a
# generalization of the classical determinant, Staic conjectured in [13] the existence
# and uniqueness, up to multiplication by a scalar, of a nonzero linear map
#     \det^{S^2}: V_d^{\otimes d(2d-1)} \longrightarrow k
# satisfying the following vanishing condition:
#     \det^{S^2}\left(\bigotimes_{1\le i<j\le 2d} v_{i,j}\right) = 0
# whenever there exist three indices 1 ≤ x < y < z ≤ 2d such that
#     v_{x,y} = v_{x,z} = v_{y,z}.

import json
from itertools import combinations

PAPER_STATEMENT = (
    "Let k be a field and let V_d be a d-dimensional vector space over k. "
    "Motivated by a generalization of the classical determinant, Staic conjectured "
    "in [13] the existence and uniqueness, up to multiplication by a scalar, "
    "of a nonzero linear map "
    r"\det^{S^2}: V_d^{\otimes d(2d-1)} \longrightarrow k "
    "satisfying the following vanishing condition: "
    r"\det^{S^2}\left(\bigotimes_{1\le i<j\le 2d} v_{i,j}\right) = 0 "
    "whenever there exist three indices 1 ≤ x < y < z ≤ 2d such that "
    "v_{x,y} = v_{x,z} = v_{y,z}."
)

WITNESS = json.loads(r'''{
  "d": 6,
  "field": "F_2",
  "encoding": "Bit r of a mask is coordinate r, starting at bit 0.",
  "labels_F": [0,1,2,3,4,5,6,7,8,9,10,11],
  "labels_G": [0,2,1,3,4,5,6,7,8,9,10,11],
  "definition": "For either label list L, set a_i=L[i-1] for vertices i=1,...,12. On pure tensors take the product over i<j of (a_i+a_j) dot v_ij in F_2, and extend linearly.",
  "probe_edge_order": "Lexicographic (i,j), 1 <= i < j <= 12.",
  "probe_tensors": [
    [1,2,1,4,1,2,1,8,1,2,1,
     1,2,1,4,1,2,1,8,1,2,
     1,2,1,4,1,2,1,8,1,
     1,2,1,4,1,2,1,8,
     1,2,1,4,1,2,1,
     1,2,1,4,1,2,
     1,2,1,4,1,
     1,2,1,4,
     1,2,1,
     1,2,
     1],
    [2,1,1,4,1,2,1,8,1,2,1,
     1,1,2,1,4,1,2,1,8,1,
     2,1,4,1,2,1,8,1,2,
     1,2,1,4,1,2,1,8,
     1,2,1,4,1,2,1,
     1,2,1,4,1,2,
     1,2,1,4,1,
     1,2,1,4,
     1,2,1,
     1,2,
     1]
  ],
  "evaluation_matrix_rows_F_G": [[1,0],[0,1]]
}''')


def decide(w):
    d = w["d"]
    if type(d) is not int or d < 2 or w["field"] != "F_2":
        return False, "The dimension or field is incompatible with this binary witness."

    vertices = range(1, 2*d + 1)
    edges = list(combinations(vertices, 2))
    triangles = list(combinations(vertices, 3))
    vectors = range(1 << d)
    parity = [bin(v).count("1") % 2 for v in vectors]

    def valid_tuple(values, length):
        return len(values) == length and all(
            type(v) is int and v in vectors for v in values
        )

    forms = []
    for name in ("F", "G"):
        labels = w["labels_" + name]
        if not valid_tuple(labels, 2*d):
            return False, f"{name} does not give one d-bit label per vertex."

        # Each mask represents a linear dot product in its own tensor slot.
        # Their product is multilinear, so it induces a linear map on the tensor power.
        form = {(i, j): labels[i-1] ^ labels[j-1] for i, j in edges}
        if 0 in form.values():
            return False, f"{name} has a zero edge factor, so it is the zero map."

        for x, y, z in triangles:
            a, b, c = form[x, y], form[x, z], form[y, z]
            for v in vectors:
                if parity[a & v] * parity[b & v] * parity[c & v]:
                    # Every other mask is nonzero, so its slot can independently
                    # be assigned a basis vector on which that factor equals one.
                    return False, (
                        f"{name} can be nonzero with common vector {v} on "
                        f"triangle {(x, y, z)}."
                    )
        forms.append(form)

    probes = w["probe_tensors"]
    if len(probes) != 2 or not all(valid_tuple(p, d*(2*d-1)) for p in probes):
        raise ValueError("Expected two probes with one d-bit vector per tensor slot.")

    # Recompute every entry without using the claimed evaluation matrix.
    matrix = [
        [int(all(parity[form[e] & v] for e, v in zip(edges, p))) for p in probes]
        for form in forms
    ]
    (a, b), (c, e) = matrix
    if (a*e - b*c) % 2:
        certificate = (
            f"The recomputed probe matrix {matrix} has determinant 1 in F_2, "
            "so the induced linear maps are nonzero and not scalar multiples."
        )
    else:
        # Singular probes alone are inconclusive. On pure input tuples the
        # support is the Cartesian product of the nonempty edge supports.
        # Its projection onto an edge recovers that binary form's entire 1-set.
        if forms[0] == forms[1]:
            return False, "The two products have identical edge forms and define the same map."
        certificate = (
            "Their nonempty supports differ on an edge projection, "
            "so the maps are distinct and cannot be scalar multiples over F_2."
        )

    return True, (
        f"Both multilinear products vanish for all {len(vectors)} common vectors "
        f"on each of the {len(triangles)} triangles, regardless of the other slots. "
        + certificate
    )


if __name__ == "__main__":
    refutes, reason = decide(WITNESS)
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
