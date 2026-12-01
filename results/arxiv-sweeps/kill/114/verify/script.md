```python
import json
from fractions import Fraction
from itertools import product
from math import prod

WITNESS = r'''{"n": 5, "edges": [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2]], "W": {"blocks": ["[0,1/2)", "[1/2,1]"], "matrix": [["9/10", "0"], ["0", "9/10"]]}, "expectation": "9547/160000", "bound": "1/16"}'''


def check(witness):
    n = witness["n"]
    if type(n) is not int or n < 1:
        return False, "The vertex count is not a positive integer."

    edges = set()
    for edge in witness["edges"]:
        if len(edge) != 2 or not all(type(v) is int and 0 <= v < n for v in edge):
            return False, "An edge does not specify two valid vertices."
        u, v = sorted(edge)
        if u == v or (u, v) in edges:
            return False, "The graph contains a loop or a repeated undirected edge."
        edges.add((u, v))
    if not edges:
        return False, "The graph has no edges."

    blocks = witness["W"]["blocks"]
    widths = []
    end = Fraction(0)
    for i, block in enumerate(blocks):
        closing = "]" if i == len(blocks) - 1 else ")"
        if not (block.startswith("[") and block.endswith(closing)):
            return False, "The block endpoints do not follow the stated partition convention."
        lo, hi = map(Fraction, block[1:-1].split(","))
        if lo != end or not (lo < hi <= 1):
            return False, "The blocks do not form consecutive intervals in [0,1]."
        widths.append(hi - lo)
        end = hi
    if end != 1:
        return False, "The blocks do not cover [0,1]."

    matrix = [[Fraction(x) for x in row] for row in witness["W"]["matrix"]]
    k = len(widths)
    if len(matrix) != k or any(len(row) != k for row in matrix):
        return False, "The matrix dimensions do not match the block count."
    for i in range(k):
        for j in range(k):
            if not (0 <= matrix[i][j] <= 1) or matrix[i][j] != matrix[j][i]:
                return False, "The matrix does not define a symmetric function into [0,1]."

    expectation = Fraction(0)
    for labels in product(range(k), repeat=n):
        mass = prod(widths[i] for i in labels)
        weights = [matrix[labels[u]][labels[v]] for u, v in edges]
        expectation += mass * (prod(weights) + prod(1 - p for p in weights))

    bound = Fraction(1, 2 ** (len(edges) - 1))
    refutes = expectation < bound
    relation = "below" if refutes else "not below"
    return refutes, f"The exact expectation {expectation} is {relation} the bound {bound}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
