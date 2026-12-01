```python
import json
from sympy import Matrix

WITNESS = '{"r": 2, "vertices": [1, 2, 3], "edges": [[1, 2]]}'


def check(witness):
    r = witness["r"]
    if type(r) is not int or r < 2:
        return False, "The claimed rank is outside the conjecture's domain."

    vertices = witness["vertices"]
    order = len(vertices)
    index = {v: i for i, v in enumerate(vertices)}
    if len(index) != order:
        return False, "The vertex list contains duplicate labels."

    adjacency = [[0] * order for _ in vertices]
    for edge in witness["edges"]:
        if len(edge) != 2 or any(v not in index for v in edge):
            return False, "An edge does not specify two listed vertices."
        i, j = (index[v] for v in edge)
        if i == j or adjacency[i][j]:
            return False, "The edge list contains a loop or a repeated edge."
        adjacency[i][j] = adjacency[j][i] = 1

    # Each row indicates the open neighborhood in the same vertex order.
    if len({tuple(row) for row in adjacency}) != order:
        return False, "Two vertices have the same open neighborhood."

    rank = Matrix(adjacency).rank()  # Exact elimination on integer entries.
    if rank != r:
        return False, f"The adjacency matrix has rank {rank}, not {r}."

    if r % 2 == 0:
        proposed = 2 ** ((r + 2) // 2) - 2
    else:
        proposed = 5 * 2 ** ((r - 3) // 2) - 2

    if order > proposed:
        return True, f"The reduced graph has rank {r} and {order} vertices, so m({r}) >= {order} > n({r}) = {proposed}."
    return False, f"The witness has {order} vertices and does not exceed n({r}) = {proposed}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
