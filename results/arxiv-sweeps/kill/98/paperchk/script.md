```python
# Barra, Saputro, and Tanaka, arXiv:2611.16338v1, Introduction.
# Excerpts, with displayed fractions written inline:
#
# Let s be a positive integer. A total edge irregular s-labeling of a finite simple graph G with
# vertex set V (G) and edge set E(G) is a mapping φ : V (G) ∪ E(G) → [1, s] := {1, 2, . . . , s}
# such that the edge weights φ(u) + φ(uv) + φ(v) are distinct for all uv ∈ E(G). The total
# edge irregularity strength of G, denoted by tes(G), is the least positive integer s for which
# such a labeling exists.
#
# For every graph G with a nonempty edge set, Bača et al. [5] established the bounds
#     tes(G) ≥ max{⌈(|E(G)| + 2)/3⌉, ⌈(∆(G) + 1)/2⌉},                         (1)
# where ∆(G) is the maximum degree of G.
#
# Subsequently, Ivančo and Jendrol’ [14] conjectured that this lower bound is attained by every
# graph except K5 . More precisely, they conjectured that
#     tes(G) = max{⌈(|E(G)| + 2)/3⌉, ⌈(∆(G) + 1)/2⌉},
# which they subsequently proved to hold for all trees.

import json
from itertools import product

PAPER_STATEMENT = (
    "Subsequently, Ivančo and Jendrol’ [14] conjectured that this lower bound is attained by every "
    "graph except K5 . More precisely, they conjectured that "
    "tes(G) = max{⌈(|E(G)| + 2)/3⌉, ⌈(∆(G) + 1)/2⌉}, "
    "which they subsequently proved to hold for all trees."
)

WITNESS = """{
    "vertices": [0, 1, 2, 3, 4, 5],
    "edges": [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4],
              [2, 3], [2, 4], [3, 4]],
    "bound": 4
}"""


def admits_labeling(vertices, edges, s):
    for values in product(range(1, s + 1), repeat=len(vertices)):
        label = dict(zip(vertices, values))
        bases = sorted(label[u] + label[v] for u, v in edges)

        # Each weight can be any integer in [base + 1, base + s].
        # Both interval ends are sorted, so swapping adjacent inverted
        # weights preserves feasibility. Thus increasing weights suffice,
        # and choosing the smallest possible one leaves most room later.
        previous = 0
        for base in bases:
            previous = max(previous + 1, base + 1)
            if previous > base + s:
                break
        else:
            return True
    return False


def ceil_div(a, b):
    return (a + b - 1) // b


def decide(witness):
    vertices = witness["vertices"]
    degree = dict.fromkeys(vertices, 0)
    edges = set()
    if len(degree) != len(vertices):
        return False, "The vertex list repeats a vertex."

    for pair in witness["edges"]:
        if len(pair) != 2:
            return False, "An edge does not have two endpoints."
        u, v = sorted(pair)
        if u not in degree or v not in degree or u == v or (u, v) in edges:
            return False, "The edges do not specify a simple graph on the listed vertices."
        edges.add((u, v))
        degree[u] += 1
        degree[v] += 1

    n, m = len(vertices), len(edges)
    if m == 0:
        return False, "The edge set is empty."
    if n == 5 and m == 10:
        return False, "The graph is the excluded K5."

    delta = max(degree.values())
    bound = max(ceil_div(m + 2, 3), ceil_div(delta + 1, 2))
    # Equation (1) rules out smaller s. At s = m, vertex labels 1
    # and distinct edge labels 1 through m always suffice.
    strength = next(s for s in range(bound, m + 1) if admits_labeling(vertices, edges, s))
    isolates = sum(d == 0 for d in degree.values())
    reason = (
        f"The graph has {n} vertices ({isolates} isolated), {m} edges and maximum degree "
        f"{delta}; it is not the excluded K5, and the conjectured value is {bound}. "
        f"Exhaustive vertex labeling with exact edge-weight assignment gives tes(G) = {strength}."
    )
    return strength != bound, reason


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
