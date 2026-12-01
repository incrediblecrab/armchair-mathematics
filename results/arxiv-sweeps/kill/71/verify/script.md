```python
import json
from itertools import product

import networkx as nx
import numpy as np


WITNESS = r'''{
  "n": 78,
  "edges": [
    [0,3],[3,6],[3,10],[6,7],[7,8],[8,9],[9,10],[10,11],[11,12],[12,13],[13,6],[7,11],[9,13],[8,14],[12,18],
    [14,15],[15,16],[16,17],[17,18],[18,19],[19,20],[20,21],[21,14],[15,19],[17,21],[16,22],[20,26],
    [22,23],[23,24],[24,25],[25,26],[26,27],[27,28],[28,29],[29,22],[23,27],[25,29],[24,1],[28,2],
    [0,4],[4,30],[4,34],[30,31],[31,32],[32,33],[33,34],[34,35],[35,36],[36,37],[37,30],[31,35],[33,37],[32,38],[36,42],
    [38,39],[39,40],[40,41],[41,42],[42,43],[43,44],[44,45],[45,38],[39,43],[41,45],[40,46],[44,50],
    [46,47],[47,48],[48,49],[49,50],[50,51],[51,52],[52,53],[53,46],[47,51],[49,53],[48,1],[52,2],
    [0,5],[5,54],[5,58],[54,55],[55,56],[56,57],[57,58],[58,59],[59,60],[60,61],[61,54],[55,59],[57,61],[56,62],[60,66],
    [62,63],[63,64],[64,65],[65,66],[66,67],[67,68],[68,69],[69,62],[63,67],[65,69],[64,70],[68,74],
    [70,71],[71,72],[72,73],[73,74],[74,75],[75,76],[76,77],[77,70],[71,75],[73,77],[72,1],[76,2]
  ],
  "edge_colors": [
    2,1,null,2,3,2,3,2,3,2,3,1,1,1,1,2,3,2,3,2,3,2,3,1,1,1,1,2,3,2,3,2,3,2,3,1,1,1,1,
    3,2,null,3,1,3,1,3,1,3,1,2,2,2,2,3,1,3,1,3,1,3,1,2,2,2,2,3,1,3,1,3,1,3,1,2,2,2,2,
    1,3,null,1,2,1,2,1,2,1,2,3,3,3,3,1,2,1,2,1,2,1,2,3,3,3,3,1,2,1,2,1,2,1,2,3,3,3,3
  ],
  "uncolorable_vertex_sets": [[3,6,7,8,9,10,11,12,13],[4,30,31,32,33,34,35,36,37],[5,54,55,56,57,58,59,60,61]],
  "oddness": 8,
  "resistance": 3
}'''


def minimum_cost(stars, vertex_cost):
    """Minimize the sum of vertex costs over all assignments of edge labels."""
    q = vertex_cost.shape[0]
    factors = [(star, vertex_cost) for star in stars]
    while True:
        bags = {}
        for scope, _ in factors:
            for edge in scope:
                bags.setdefault(edge, set()).update(scope)
        if not bags:
            return sum(cost.item() for _, cost in factors)

        # Only factors containing this edge depend on its label. Sum them,
        # then minimize over that label for each assignment of the other labels.
        edge = min(bags, key=lambda e: (len(bags[e]), e))
        bag = tuple(sorted(bags[edge]))
        total = np.zeros((q,) * len(bag), dtype=np.int64)
        remaining = []
        for scope, cost in factors:
            if edge in scope:
                # All scopes are sorted, so singleton axes align shared labels.
                total += cost.reshape(tuple(q if e in scope else 1 for e in bag))
            else:
                remaining.append((scope, cost))
        axis = bag.index(edge)
        remaining.append((bag[:axis] + bag[axis + 1:], total.min(axis=axis)))
        factors = remaining


def check(witness):
    n, edges = witness["n"], witness["edges"]
    if type(n) is not int or n < 0:
        return False, "The vertex count is invalid."

    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    for i, pair in enumerate(edges):
        if (not isinstance(pair, list) or len(pair) != 2
                or any(type(v) is not int or not 0 <= v < n for v in pair)):
            return False, "An edge does not specify two vertices in the declared range."
        u, v = pair
        if u == v or graph.has_edge(u, v):
            return False, "The graph contains a loop or a repeated undirected edge."
        graph.add_edge(u, v, index=i)

    stars = [tuple(sorted(d["index"] for d in graph[v].values())) for v in graph]
    if any(len(star) != 3 for star in stars):
        return False, "The graph is not cubic."
    if next(nx.bridges(graph), None) is not None:
        return False, "The graph contains a bridge."

    # One forbidden vertex costs more than any feasible total for either problem.
    forbidden = 1 + max(n, 2 * len(edges))

    # Exactly one incident 0 leaves a spanning 2-factor labelled with 1 and 2.
    # Alternating labels costs no equal-label vertices on an even cycle; on an
    # odd cycle at least one is necessary, and alternating achieves exactly one.
    odd_cost = np.full((3, 3, 3), forbidden, dtype=np.int64)
    for labels in product(range(3), repeat=3):
        if labels.count(0) == 1:
            odd_cost[labels] = int(len(set(labels)) == 2)
    omega = minimum_cost(stars, odd_cost)

    # Here 0 means deleted. Count deleted incidences, charging each edge twice.
    deletion_cost = np.full((4, 4, 4), forbidden, dtype=np.int64)
    for labels in product(range(4), repeat=3):
        kept = [c for c in labels if c != 0]
        if len(kept) == len(set(kept)):
            deletion_cost[labels] = labels.count(0)
    twice_r = minimum_cost(stars, deletion_cost)
    assert omega < forbidden and twice_r < forbidden and twice_r % 2 == 0

    refutes = omega > twice_r
    relation = ">" if refutes else "<="
    return refutes, (
        f"The graph is simple, bridgeless, and cubic with oddness {omega} "
        f"and resistance {twice_r // 2}, so {omega} {relation} {twice_r}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
