```python
import json
from itertools import combinations
from math import prod

WITNESS = json.loads(r'''{
  "d": 6,
  "field": "F_2",
  "encoding": "Bit r of a mask is coordinate r, starting at bit 0.",
  "labels_F": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  "labels_G": [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  "definition": "For either label list L, set a_i=L[i-1] for vertices i=1,...,12. On pure tensors take the product over i<j of (a_i+a_j) dot v_ij in F_2, and extend linearly.",
  "probe_edge_order": "Lexicographic (i,j), 1 <= i < j <= 12.",
  "probe_tensors": [
    [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 2, 1, 4, 1, 2, 1, 8, 1, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 1, 2, 1, 4, 1, 2, 1, 2, 1, 4, 1, 1, 2, 1, 4, 1, 2, 1, 1, 2, 1],
    [2, 1, 1, 4, 1, 2, 1, 8, 1, 2, 1, 1, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 1, 2, 1, 4, 1, 2, 1, 2, 1, 4, 1, 1, 2, 1, 4, 1, 2, 1, 1, 2, 1]
  ],
  "evaluation_matrix_rows_F_G": [[1, 0], [0, 1]]
}''')


def dot(a, v):
    return bin(a & v).count("1") % 2


def check(w):
    d = w["d"]
    if type(d) is not int or d < 2 or w["field"] != "F_2":
        return False, "The witness must specify an integer dimension at least two over F_2."

    vertices = range(2 * d)
    edges = list(combinations(vertices, 2))
    n_edges = d * (2 * d - 1)
    vectors = range(1 << d)

    def valid_masks(masks, length):
        return len(masks) == length and all(type(m) is int and m in vectors for m in masks)

    probes = w["probe_tensors"]
    if len(probes) != 2 or not all(valid_masks(p, n_edges) for p in probes):
        return False, "The witness does not supply two probes with one valid vector per edge."

    matrix = []
    for name in ("F", "G"):
        labels = w["labels_" + name]
        if not valid_masks(labels, len(vertices)):
            return False, f"The labels for {name} do not specify one valid mask per vertex."

        # One linear factor per edge makes the product multilinear.
        cov = {(i, j): labels[i] ^ labels[j] for i, j in edges}
        for i, j, k in combinations(vertices, 3):
            a, b, c = cov[i, j], cov[i, k], cov[j, k]
            # A zero triangle product forces zero regardless of all other edges.
            if any(dot(a, v) * dot(b, v) * dot(c, v) for v in vectors):
                return False, f"Form {name} fails the local vanishing check on triangle {(i+1, j+1, k+1)}."

        matrix.append([
            prod(dot(cov[edge], v) for edge, v in zip(edges, probe))
            for probe in probes
        ])

    (a, b), (c, e) = matrix
    if (a * e - b * c) % 2 == 0:
        return False, f"The recomputed probe matrix {matrix} does not certify independence."
    return True, f"Both forms vanish on every triangle equality, and their probe matrix {matrix} has determinant one over F_2."


if __name__ == "__main__":
    refutes, reason = check(WITNESS)
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
