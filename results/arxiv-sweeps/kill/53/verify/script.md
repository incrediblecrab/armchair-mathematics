```python
import json
from itertools import combinations

WITNESS = """{"r": 3, "k": 7, "n": 8, "t": 3, "edges": [[1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 3, 8], [2, 3, 4], [2, 3, 5]]}"""


def two_connected(graph):
    if len(graph) < 3:
        return False
    for omitted in [None, *graph]:
        root = next(v for v in graph if v != omitted)
        seen = {root}
        stack = [root]
        while stack:
            for v in graph[stack.pop()]:
                if v != omitted and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != len(graph) - int(omitted is not None):
            return False
    return True


def longest_berge_cycle(graph, n):
    longest = 0

    def visit(start, current, path):
        nonlocal longest
        for v in graph[current]:
            if v == start:
                # A simple incidence cycle has twice its Berge length.
                if len(path) >= 4:
                    longest = max(longest, len(path) // 2)
            elif v > start and v not in path:
                path.add(v)
                visit(start, v, path)
                path.remove(v)

    # Every cycle can start at its least vertex; edge nodes have IDs above n.
    for start in range(1, n + 1):
        visit(start, start, {start})
    return longest


def construction_sizes(r, k, t):
    h2, h3 = set(), set()
    for i in range(t):
        first = 3 + i * (r - 1)
        block = [1, 2, *range(first, first + r - 1)]
        choices = list(combinations(block, r))
        take = (k - 1) // 2 + int(i == 0 and k % 2 == 0)
        # Blocks share only two vertices, so no r-edge can occur in two blocks.
        # Thus any choice of 'take' edges gives the same total as this one.
        h2.update(choices[:take])
        if k == 2 * r + 1:
            h3.update(choices)
    sizes = {"H2": len(h2)}
    if k == 2 * r + 1:
        sizes["H3"] = len(h3)
    return sizes


def check(w):
    r, k, n, t = (w[key] for key in ("r", "k", "n", "t"))
    if not all(type(x) is int for x in (r, k, n, t)):
        return False, "The parameters are not all integers."
    if r < 3 or not 1 <= k <= 2 * r + 1 or t < 1 or n != t * (r - 1) + 2:
        return False, "The parameters are outside the conjecture's domain."

    graph = {v: set() for v in range(1, n + 1)}
    edges = set()
    for node, raw in enumerate(w["edges"], start=n + 1):
        if not all(type(v) is int and 1 <= v <= n for v in raw):
            return False, "An edge contains an invalid vertex."
        edge = frozenset(raw)
        if len(raw) != r or len(edge) != r:
            return False, "An edge does not list exactly r distinct vertices."
        if edge in edges:
            return False, "The witness repeats a hyperedge."
        edges.add(edge)
        graph[node] = edge
        for v in edge:
            graph[v].add(node)

    if not two_connected(graph):
        return False, "The incidence graph is not 2-connected."
    longest = longest_berge_cycle(graph, n)
    if longest >= k:
        return False, f"The witness has a Berge cycle of length {longest}."

    sizes = construction_sizes(r, k, t)
    if len(edges) <= max(sizes.values()):
        return False, "The witness does not exceed the largest construction's edge count."
    counts = ", ".join(f"{name}: {size}" for name, size in sizes.items())
    return True, (
        f"The 2-connected witness has longest Berge cycle length {longest} < {k} "
        f"and {len(edges)} edges, exceeding every listed construction ({counts})."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
