```python
import json
from functools import lru_cache
from itertools import product

WITNESS = """
{
  "n": 8,
  "edges": [[0,1],[0,2],[1,2],[1,3],[2,3],[0,4],[3,4],[2,5],[4,5],[1,6],[4,6],[4,7]],
  "t": 16,
  "configuration": [0,0,0,0,2,0,0,14],
  "smaller_obstructions": [
    [1,1,0,0,0,0,0,0], [1,1,1,0,0,0,0,0], [1,1,1,1,0,0,0,0],
    [1,1,1,1,1,0,0,0], [1,1,1,1,1,1,0,0], [1,1,1,1,1,1,1,0],
    [1,1,1,1,1,1,1,1], [0,0,0,0,9,0,0,0], [0,9,0,0,0,0,0,1],
    [0,0,0,0,10,0,0,1], [0,0,0,0,0,0,0,12], [0,1,0,0,1,0,0,11],
    [0,1,0,0,0,0,0,13], [0,0,0,0,0,0,0,15]
  ]
}
"""


def check(w):
    n, t = w["n"], w["t"]
    if type(n) is not int or n < 1 or type(t) is not int or t < 2:
        return False, "The vertex count or proposed size is invalid."

    adj = [set() for _ in range(n)]
    for edge in w["edges"]:
        if len(edge) != 2 or any(type(v) is not int or not 0 <= v < n for v in edge):
            return False, "An edge has invalid endpoints."
        u, v = edge
        if u == v or v in adj[u]:
            return False, "The edge list contains a loop or a repeated edge."
        adj[u].add(v)
        adj[v].add(u)

    color = {0: 0}
    stack = [0]
    odd_cycle = False
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in color:
                color[v] = 1 - color[u]
                stack.append(v)
            elif color[v] == color[u]:
                odd_cycle = True
    if len(color) != n:
        return False, "The graph is disconnected."
    if not odd_cycle:
        return False, "The graph is bipartite."

    def valid(c):
        return len(c) == n and all(type(x) is int and x >= 0 for x in c)

    @lru_cache(maxsize=None)
    def clearable(c):
        if sum(c) == 1:
            return True
        # Every legal move reduces the total by one, so this recursion is finite.
        child = list(c)
        for u, count in enumerate(c):
            if count < 2:
                continue
            child[u] -= 2
            for v in adj[u]:
                child[v] += 1
                if clearable(tuple(child)):
                    return True
                child[v] -= 1
            child[u] += 2
        return False

    c = tuple(w["configuration"])
    if not valid(c) or sum(c) != t:
        return False, "The proposed configuration is invalid or has the wrong size."
    if clearable(c):
        return False, f"The proposed size-{t} obstruction is clearable."

    obstructed_sizes = set()
    for entry in w["smaller_obstructions"]:
        c = tuple(entry)
        if not valid(c) or sum(x > 1 for x in c) > 1:
            return False, "A proposed smaller obstruction is not an almost stacked configuration."
        size = sum(c)
        if not 2 <= size < t:
            return False, "A proposed smaller obstruction has a size outside the required range."
        if clearable(c):
            return False, f"A proposed size-{size} obstruction is clearable."
        obstructed_sizes.add(size)
    for size in range(2, t):
        if size not in obstructed_sizes:
            return False, f"The witness lacks an almost stacked obstruction at size {size}."

    # Outside the designated pile vertex, every count must be zero or one.
    for pile in range(n):
        for others in product((0, 1), repeat=n - 1):
            remainder = t - sum(others)
            if remainder < 0:
                continue
            c = others[:pile] + (remainder,) + others[pile:]
            if not clearable(c):
                return False, f"The almost stacked size-{t} configuration {c} is not clearable."

    return True, (
        f"The least size at which every almost stacked configuration is clearable is {t}, "
        f"but the supplied size-{t} configuration is not clearable."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
