```python
import json
from itertools import permutations, product

WITNESS = '{"k": 2, "vertices": [1, 2], "arcs": [[1, 2]], "word": "+-"}'


def check(w):
    k, vertices, word = w["k"], w["vertices"], w["word"]
    if type(k) is not int or k < 1:
        return False, "The claimed k is not a positive integer."

    n = len(vertices)
    index = {v: i for i, v in enumerate(vertices)}
    if len(index) != n:
        return False, "The vertex list contains a duplicate."

    arcs = set()
    for arc in w["arcs"]:
        if not isinstance(arc, list) or len(arc) != 2:
            return False, "An arc is not an ordered pair."
        u, v = arc
        if u not in index or v not in index or u == v:
            return False, "An arc has an unlisted endpoint or is a loop."
        arcs.add((index[u], index[v]))

    if (not isinstance(word, str) or len(word) != k
            or any(sign not in "+-" for sign in word)
            or sum(a != b for a, b in zip(word, word[1:])) != 1):
        return False, "The word does not describe a two-block path with k arcs."

    chi = next(
        q for q in range(n + 1)
        if any(all(colors[u] != colors[v] for u, v in arcs)
               for colors in product(range(q), repeat=n))
    )
    if chi != k:
        return False, f"The chromatic number is {chi}, not {k}."

    if n < k + 1:
        return True, (f"The digraph has chromatic number {chi} but only {n} vertices, "
                      f"whereas the path {word!r} requires {k + 1} distinct vertices.")

    for path in permutations(range(n), k + 1):
        if all(((u, v) if sign == "+" else (v, u)) in arcs
               for u, v, sign in zip(path, path[1:], word)):
            return False, f"The digraph contains the path {word!r}."

    return True, f"The digraph has chromatic number {chi} and contains no path realizing {word!r}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
