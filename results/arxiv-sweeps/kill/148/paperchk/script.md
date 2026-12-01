```python
# arXiv:2610.09650v1, §3:
# Hypothesis 3.2 (Almost Stacked Hypothesis). Let G be a finite connected graph.
# (1) stack(G) is the least integer t ≥ 2 such that every almost stacked configuration
#     in Conf t (G) is stackable.
# (2) If G is non-bipartite, then clear(G) is the least integer t ≥ 2 such that every
#     almost stacked configuration in Conf t (G) is clearable.
#
# §2:
# Let G be a finite simple graph. A configuration on G is a function c : V (G) → N,
# where c(v) denotes the number of pebbles at v. Its size is
#                         ∥c∥ = ∑_{v∈V (G)} c(v),
# and its support is
#                         supp(c) = {v ∈ V (G) : c(v) > 0}.
# Let Conf (G) denote the set of all configurations on G, and let
#                         Conf t (G) = {c ∈ Conf (G) : ∥c∥ = t}.
#
# If c ∈ Conf (G) and uv ∈ E(G) with c(u) ≥ 2, then the pebbling step u ⇒ v is
# applicable to c. Its result is the configuration c′ = c[u ⇒ v] defined by
#       c′ (u) = c(u) − 2,  c′ (v) = c(v) + 1,  c′ (w) = c(w) for w ∉ {u, v}.
# For configurations c, c′ ∈ Conf (G) we write
#                                  c ↦ c′
# to mean that c′ is reachable from c by a sequence of pebbling steps. When the
# graph needs to be indicated explicitly, we write G : c ↦ c′ . We also define
#                         PeblG (c) = {c′ ∈ Conf (G) : c ↦ c′ }.
#
# Definition 2.1 (Stacking and clearing). A configuration is stacked if its support
# has size 1, and it is stacked at v if supp(c) = {v}. A configuration is cleared if
# its size is 1. A configuration c is stackable if some stacked configuration lies in
# PeblG (c); it is stackable at v if some configuration stacked at v lies in PeblG (c). It
# is clearable if some cleared configuration lies in PeblG (c).
#    Following [4], we define the stacking number only for connected graphs and the
# clearing number only for connected non-bipartite graphs. If G is connected, then the
# stacking number stack(G) is the least integer t ≥ 2 such that every configuration
# in Conf t (G) is stackable. If G is connected and non-bipartite, then the clearing
# number clear(G) is the least integer t ≥ 2 such that every configuration in Conf t (G)
# is clearable.
#
# Definition 3.1 (Almost stacked configurations). Let G be a graph. A configuration
# c on G is called almost stacked if there exists a vertex v0 ∈ V (G) such that
#                         c(u) ≤ 1      for all u ∈ V (G) \ {v0 }.
# We then say that c is almost stacked at v0 .

import json
from functools import lru_cache
from itertools import product


PAPER_STATEMENT = (
    "Hypothesis 3.2 (Almost Stacked Hypothesis). Let G be a finite connected graph.\n"
    "(2) If G is non-bipartite, then clear(G) is the least integer t ≥ 2 such that every\n"
    "    almost stacked configuration in Conf t (G) is clearable."
)

WITNESS = r"""
{
  "n": 8,
  "edges": [[0,1],[0,2],[1,2],[1,3],[2,3],[0,4],[3,4],[2,5],[4,5],[1,6],[4,6],[4,7]],
  "t": 16,
  "configuration": [0,0,0,0,2,0,0,14],
  "smaller_obstructions": [
    [1,1,0,0,0,0,0,0],
    [1,1,1,0,0,0,0,0],
    [1,1,1,1,0,0,0,0],
    [1,1,1,1,1,0,0,0],
    [1,1,1,1,1,1,0,0],
    [1,1,1,1,1,1,1,0],
    [1,1,1,1,1,1,1,1],
    [0,0,0,0,9,0,0,0],
    [0,9,0,0,0,0,0,1],
    [0,0,0,0,10,0,0,1],
    [0,0,0,0,0,0,0,12],
    [0,1,0,0,1,0,0,11],
    [0,1,0,0,0,0,0,13],
    [0,0,0,0,0,0,0,15]
  ]
}
"""


def almost_stacked_configs(n, size):
    for root in range(n):
        for other in product((0, 1), repeat=n - 1):
            pile = size - sum(other)
            # If every count is binary, use root 0 to emit the state just once.
            if pile >= 2 or (root == 0 and pile >= 0):
                yield other[:root] + (pile,) + other[root:]


def decide(w):
    n, t = w["n"], w["t"]
    if type(n) is not int or n < 1:
        return False, "The witness does not specify a nonempty finite vertex set."
    adj = [[] for _ in range(n)]
    for edge in w["edges"]:
        if len(edge) != 2 or any(type(v) is not int or not 0 <= v < n for v in edge):
            return False, "An edge is not a pair of vertices of the claimed graph."
        u, v = edge
        if u == v or v in adj[u]:
            return False, "The edge list is not that of a simple graph."
        adj[u].append(v)
        adj[v].append(u)

    color = {0: 0}
    pending = [0]
    odd_cycle = False
    while pending:
        u = pending.pop()
        for v in adj[u]:
            if v not in color:
                color[v] = 1 - color[u]
                pending.append(v)
            elif color[v] == color[u]:
                odd_cycle = True
    if len(color) != n:
        return False, "The graph is not connected."
    if not odd_cycle:
        return False, "The graph is bipartite."

    def valid(c):
        return len(c) == n and all(type(x) is int and x >= 0 for x in c)

    initial = tuple(w["configuration"])
    if type(t) is not int or t < 2 or not valid(initial) or sum(initial) != t:
        return False, "The claimed obstruction is not a configuration of the stated size t ≥ 2."

    def successors(c):
        for u, count in enumerate(c):
            if count >= 2:
                d = list(c)
                d[u] -= 2
                for v in adj[u]:
                    d[v] += 1
                    yield tuple(d)
                    d[v] -= 1

    @lru_cache(maxsize=None)
    def clearable(c):
        # Every successor has one fewer pebble, so this is induction on size.
        return sum(c) == 1 or any(clearable(d) for d in successors(c))

    if clearable(initial):
        return False, f"The supplied size-{t} configuration can reach a single pebble."

    ruled_out = set()
    for raw in w["smaller_obstructions"]:
        c = tuple(raw)
        if not valid(c) or not 2 <= sum(c) < t:
            return False, "A claimed smaller obstruction is not a configuration in the stated range."
        if sum(x > 1 for x in c) <= 1 and not clearable(c):
            ruled_out.add(sum(c))

    # A failed hint proves nothing: enumerate that size instead of skipping it.
    for size in range(2, t + 1):
        if size in ruled_out:
            continue
        candidates = tuple(almost_stacked_configs(n, size))
        if all(map(clearable, candidates)):
            break
    else:
        return False, (
            f"Every size from 2 through {t} has a non-clearable almost stacked "
            "configuration, so the supplied obstruction does not separate the thresholds."
        )

    # size > n: at each size 2 through n, distinct singletons are an obstruction.
    # Thus play can continue down to size, and no descendant of initial can clear.
    obstruction = initial
    for _ in range(t - size):
        obstruction = next(successors(obstruction))
    source = "supplied" if size == t else "reachable"
    return True, (
        f"On this connected non-bipartite graph, all {len(candidates)} almost stacked "
        f"configurations of size {size} are clearable, but every size from 2 through "
        f"{size - 1} has a non-clearable almost stacked configuration. "
        f"The {source} configuration {list(obstruction)} of size {size} is not "
        f"clearable, so clear(G) > {size}."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
