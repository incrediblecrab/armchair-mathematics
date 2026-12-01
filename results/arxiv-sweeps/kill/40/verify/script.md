```python
import json
from itertools import permutations

WITNESS = """{"n": 5, "K": 4, "k": 4, "word": "+-+-", "arcs": [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3], [2, 4], [3, 4], [3, 0], [4, 0], [4, 1]]}"""


def check(witness):
    n, K, k, word = (witness[key] for key in ("n", "K", "k", "word"))
    if type(n) is not int or n < 1:
        return False, "The vertex count is not a positive integer."
    if type(K) is not int or type(k) is not int or not 3 <= k <= K:
        return False, "The parameters are not integers satisfying 3 <= k <= K."
    if not isinstance(word, str) or len(word) != k or any(s not in "+-" for s in word):
        return False, "The word is not a length-k sequence of signs."
    blocks = 1 + sum(a != b for a, b in zip(word, word[1:]))
    if blocks < 3:
        return False, f"The word has only {blocks} blocks."

    vertices = range(n)
    arcs = set()
    outdegree = [0] * n
    indegree = [0] * n
    for arc in witness["arcs"]:
        if not isinstance(arc, list) or len(arc) != 2:
            return False, "An arc is not a pair of endpoints."
        u, v = arc
        if any(type(x) is not int or x not in vertices for x in arc):
            return False, "An arc endpoint is not a vertex."
        if u == v:
            return False, f"Vertex {u} has a loop."
        if (u, v) in arcs or (v, u) in arcs:
            return False, f"More than one arc joins vertices {u} and {v}."
        arcs.add((u, v))
        outdegree[u] += 1
        indegree[v] += 1

    for v in vertices:
        if outdegree[v] + indegree[v] < K:
            return False, f"Vertex {v} has total degree below {K}."
    for u, v in permutations(vertices, 2):
        if (u, v) not in arcs and outdegree[u] + indegree[v] < K - 1:
            return False, f"The absent arc {u}->{v} violates the degree-sum bound."

    for path in permutations(vertices, k + 1):
        if all(
            ((a, b) if sign == "+" else (b, a)) in arcs
            for sign, a, b in zip(word, path, path[1:])
        ):
            return False, f"The ordered path {path} realizes the word {word}."
    return True, f"All hypotheses hold, but no ordered tuple of {k + 1} distinct vertices realizes {word}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
