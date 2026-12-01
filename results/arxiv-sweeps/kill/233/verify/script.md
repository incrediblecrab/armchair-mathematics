```python
import json
from fractions import Fraction
from itertools import combinations

WITNESS = """{
  "class_sizes": [1, 3, 3, 3, 3, 3, 3],
  "edges_with_weights": [
    [0,1,64], [0,2,64], [0,3,64], [0,4,64], [0,5,64], [0,6,64],
    [1,2,64], [1,3,-128], [1,4,64], [1,5,-128], [1,6,64],
    [2,3,64], [2,4,-128], [2,5,64], [2,6,-128],
    [3,4,64], [3,5,-128], [3,6,64], [4,5,64], [4,6,-128], [5,6,64]
  ],
  "forbidden_types": [[0,1,2], [0,3,4], [0,5,6], [1,3,5], [2,4,6]],
  "n": 19, "a": "3/19", "b": "3/19", "total_edge_weight": -576
}"""


def check(data):
    # Only the construction fields are inputs; ignore all claimed summaries.
    sizes = data["class_sizes"]
    if not sizes or any(type(s) is not int or s <= 0 for s in sizes):
        return False, "The class sizes do not define nonempty vertex classes."

    class_weights = {}
    for i, j, weight in data["edges_with_weights"]:
        if not all(type(v) is int for v in (i, j, weight)):
            return False, "An edge record contains a noninteger value."
        i, j = sorted((i, j))
        if not 0 <= i < j < len(sizes) or (i, j) in class_weights:
            return False, "The edge list does not define a simple class graph."
        class_weights[i, j] = weight

    forbidden = {tuple(sorted(t)) for t in data["forbidden_types"]}
    if any(len(t) != 3 or not all(e in class_weights for e in combinations(t, 2))
           for t in forbidden):
        return False, "A forbidden type is not a triangle of the class graph."

    # Vertex IDs are in class order, so class tuples below are already sorted.
    cls = [i for i, size in enumerate(sizes) for _ in range(size)]
    n = len(cls)
    degree = [0] * n
    weights = {}
    for u, v in combinations(range(n), 2):
        pair = (cls[u], cls[v])
        if pair in class_weights:
            weights[u, v] = class_weights[pair]
            degree[u] += 1
            degree[v] += 1

    x = Fraction(n - min(degree), n)
    if not 0 < x <= Fraction(1, 4):
        return False, "The measured minimum degree is outside the conjectured range."

    load = dict.fromkeys(weights, 0)
    for u, v, w in combinations(range(n), 3):
        sides = ((u, v), (u, w), (v, w))
        if not all(e in weights for e in sides):
            continue
        if (cls[u], cls[v], cls[w]) in forbidden:
            for e in sides:
                load[e] += 1
        elif sum(weights[e] for e in sides) < 0:
            return False, "A remaining triangle has negative edge-weight sum."

    # A decomposition with coefficients z_T would give
    # sum_e w_e = sum_T z_T * sum_{e in T} w_e >= 0.
    total = sum(weights.values())
    if total >= 0:
        return False, "The total edge weight is not negative, so it certifies no contradiction."

    y = Fraction(max(load.values()), n)
    candidate = (1 - 4*x) * (1 + 2*x) / 3
    if y >= candidate:
        return False, "The measured forbidden load is not strictly below the proposed supremum."

    # Replace each vertex by k independent twins and lift the forbidden set.
    # Each lifted edge has k choices per original forbidden third vertex.
    # Degrees and n also scale by k; every edge has k^2 copies with unchanged
    # weight. Thus failure occurs for unbounded orders at y and at every
    # larger budget, regardless of whether the supremum itself is attained.
    return True, (
        f"At x={x} every k-fold blow-up has total edge weight {total}*k^2 "
        f"but nonnegative sums on all remaining triangles, so its forbidden "
        f"load implies F({x}) <= {y} < {candidate}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
