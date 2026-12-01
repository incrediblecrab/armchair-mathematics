```python
import json
from fractions import Fraction

WITNESS = """{
  "n": 27,
  "edges": [
    [0,1],[0,2],[0,3],[0,4],[0,5],[0,6],
    [1,2],[1,3],[1,4],[1,5],[1,6],
    [2,3],[2,4],[2,5],[2,6],[3,4],[3,5],[3,6],[4,5],[4,6],[5,6],
    [0,14],[0,7],[7,14],[0,15],[0,16],[0,17],[0,18],[0,19],[0,20],
    [0,21],[0,22],[0,23],[0,24],[0,25],[0,26],
    [1,8],[8,14],[1,15],[1,16],[1,17],[1,18],[1,19],[1,20],
    [1,21],[1,22],[1,23],[1,24],[1,25],[1,26],
    [2,9],[9,14],[2,15],[2,16],[2,17],[2,18],[2,19],[2,20],
    [2,21],[2,22],[2,23],[2,24],[2,25],[2,26],
    [3,10],[10,14],[3,15],[3,16],[3,17],[3,18],[3,19],[3,20],
    [3,21],[3,22],[3,23],[3,24],[3,25],[3,26],
    [4,11],[11,14],[4,15],[4,16],[4,17],[4,18],[4,19],[4,20],
    [4,21],[4,22],[4,23],[4,24],[4,25],[4,26],
    [5,12],[12,14],[5,15],[5,16],[5,17],[5,18],[5,19],[5,20],
    [5,21],[5,22],[5,23],[5,24],[5,25],[5,26],
    [6,13],[13,14],[6,15],[6,16],[6,17],[6,18],[6,19],[6,20],
    [6,21],[6,22],[6,23],[6,24],[6,25],[6,26]
  ]
}"""


def uncovered_pair(adj):
    """Find two distinct vertices with neither an edge nor a common neighbor."""
    for u, neighbors in enumerate(adj):
        for v in range(u + 1, len(adj)):
            if v not in neighbors and neighbors.isdisjoint(adj[v]):
                return u, v
    return None


def check(witness):
    n, edges = witness["n"], witness["edges"]
    if type(n) is not int or n < 3:
        return False, "The vertex count must be an integer of at least three."
    if not isinstance(edges, list):
        return False, "The edge set is not given as a list."

    adj = [set() for _ in range(n)]
    for edge in edges:
        if not isinstance(edge, list) or len(edge) != 2:
            return False, "An edge does not have exactly two endpoints."
        if not all(type(v) is int and 0 <= v < n for v in edge):
            return False, "An endpoint is not a valid vertex label."
        u, v = edge
        if u == v:
            return False, f"Vertex {u} has a loop."
        if v in adj[u]:
            return False, f"The undirected edge {u}-{v} is repeated."
        adj[u].add(v)
        adj[v].add(u)

    pair = uncovered_pair(adj)
    if pair is not None:
        return False, f"No path of at most two edges joins {pair[0]} and {pair[1]}."

    for u, v in edges:
        adj[u].remove(v)
        adj[v].remove(u)
        pair = uncovered_pair(adj)
        adj[u].add(v)
        adj[v].add(u)
        if pair is None:
            return False, f"After deleting {u}-{v}, every pair is still within two edges."

    total = sum(len(adj[u]) + len(adj[v]) for u, v in edges)
    average = Fraction(total, len(edges))
    if average > n:
        return True, (
            f"Every pair is within two edges, each edge deletion breaks that "
            f"property, and the average edge-degree {average} exceeds {n}."
        )
    return False, f"The average edge-degree {average} does not exceed {n}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
