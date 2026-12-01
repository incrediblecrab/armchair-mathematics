```python
import json
from collections import defaultdict
from itertools import product

WITNESS = r"""
{
  "vertex_count": 130,
  "oriented_edges": [
    [0,10],[10,11],[10,12],[11,12],[11,13],[12,13],[13,14],[14,15],[14,16],[15,16],[15,17],[16,17],[17,1],
    [0,18],[18,19],[18,20],[19,20],[19,21],[20,21],[21,22],[22,23],[22,24],[23,24],[23,25],[24,25],[25,2],
    [0,26],[26,27],[26,28],[27,28],[27,29],[28,29],[29,30],[30,31],[30,32],[31,32],[31,33],[32,33],[33,3],
    [1,34],[34,35],[34,36],[35,36],[35,37],[36,37],[37,38],[38,39],[38,40],[39,40],[39,41],[40,41],[41,4],
    [1,42],[42,43],[42,44],[43,44],[43,45],[44,45],[45,46],[46,47],[46,48],[47,48],[47,49],[48,49],[49,5],
    [2,50],[50,51],[50,52],[51,52],[51,53],[52,53],[53,54],[54,55],[54,56],[55,56],[55,57],[56,57],[57,6],
    [2,58],[58,59],[58,60],[59,60],[59,61],[60,61],[61,62],[62,63],[62,64],[63,64],[63,65],[64,65],[65,7],
    [3,66],[66,67],[66,68],[67,68],[67,69],[68,69],[69,70],[70,71],[70,72],[71,72],[71,73],[72,73],[73,8],
    [3,74],[74,75],[74,76],[75,76],[75,77],[76,77],[77,78],[78,79],[78,80],[79,80],[79,81],[80,81],[81,9],
    [4,82],[82,83],[82,84],[83,84],[83,85],[84,85],[85,86],[86,87],[86,88],[87,88],[87,89],[88,89],[89,6],
    [4,90],[90,91],[90,92],[91,92],[91,93],[92,93],[93,94],[94,95],[94,96],[95,96],[95,97],[96,97],[97,8],
    [5,98],[98,99],[98,100],[99,100],[99,101],[100,101],[101,102],[102,103],[102,104],[103,104],[103,105],[104,105],[105,7],
    [5,106],[106,107],[106,108],[107,108],[107,109],[108,109],[109,110],[110,111],[110,112],[111,112],[111,113],[112,113],[113,9],
    [6,114],[114,115],[114,116],[115,116],[115,117],[116,117],[117,118],[118,119],[118,120],[119,120],[119,121],[120,121],[121,9],
    [7,122],[122,123],[122,124],[123,124],[123,125],[124,125],[125,126],[126,127],[126,128],[127,128],[127,129],[128,129],[129,8]
  ],
  "resistance": 2,
  "edge_colours_in_order_0_means_deleted": [
    3,1,2,3,2,1,3,1,2,3,2,1,0,
    1,2,3,1,3,2,1,2,3,1,3,2,1,
    2,1,3,2,3,1,2,1,3,2,3,1,2,
    1,2,3,1,3,2,1,2,3,1,3,2,1,
    3,1,2,3,2,1,3,1,2,3,2,1,3,
    3,1,2,3,2,1,3,1,2,3,2,1,0,
    2,1,3,2,3,1,2,1,3,2,3,1,2,
    3,1,2,3,2,1,3,1,2,3,2,1,3,
    1,2,3,1,3,2,1,2,3,1,3,2,1,
    3,1,2,3,2,1,3,1,2,3,2,1,3,
    2,1,3,2,3,1,2,1,3,2,3,1,2,
    1,2,3,1,3,2,1,2,3,1,3,2,1,
    2,1,3,2,3,1,2,1,3,2,3,1,2,
    1,2,3,1,3,2,1,2,3,1,3,2,1,
    3,1,2,3,2,1,3,1,2,3,2,1,3
  ],
  "certified_flow_resistance_lower_bound": 3
}
"""


def is_bridge(skip, edges, incident):
    start, target = edges[skip]
    seen = {start}
    stack = [start]
    while stack:
        v = stack.pop()
        for e in incident[v]:
            if e == skip:
                continue
            a, b = edges[e]
            u = b if a == v else a
            if u == target:
                return False
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return True


def proper_at_vertex(values):
    kept = [x for x in values if x != 0]
    return len(kept) == len(set(kept))


def merge_order(incident):
    # Small boundaries keep the tables small; the order does not affect the minimum.
    boundary = {v: frozenset(es) for v, es in enumerate(incident)}
    steps = []
    while True:
        neighbours = {
            i: {j for j, b in boundary.items() if i != j and not a.isdisjoint(b)}
            for i, a in boundary.items()
        }
        best = min(
            ((len(boundary[i] ^ boundary[j]), len(boundary[i] | boundary[j]),
              -len(neighbours[i] & neighbours[j]), i, j)
             for i in boundary for j in neighbours[i] if i < j),
            default=None,
        )
        if best is None:
            return steps
        i, j = best[-2:]
        k = len(incident) + len(steps)
        boundary[k] = boundary.pop(i) ^ boundary.pop(j)
        steps.append((i, j, k))


def project(row, positions):
    return tuple(row[i] for i in positions)


def merge(left, right):
    # Each row gives the minimum number of internal zeros for its boundary values.
    a, left_rows = left
    b, right_rows = right
    shared = tuple(e for e in a if e in b)
    ai = tuple(a.index(e) for e in shared)
    bi = tuple(b.index(e) for e in shared)
    ao = tuple(i for i, e in enumerate(a) if e not in shared)
    bo = tuple(i for i, e in enumerate(b) if e not in shared)

    by_shared = defaultdict(list)
    for row, cost in right_rows.items():
        by_shared[project(row, bi)].append((project(row, bo), cost))

    result = {}
    for row, cost in left_rows.items():
        common = project(row, ai)
        prefix = project(row, ao)
        # Shared edges become internal at exactly this merge.
        base = cost + common.count(0)
        for suffix, other_cost in by_shared.get(common, ()):
            key = prefix + suffix
            candidate = base + other_cost
            old = result.get(key)
            if old is None or candidate < old:
                result[key] = candidate
    return project(a, ao) + project(b, bo), result


def exact_minimum(edges, incident, steps, flow):
    domain = range(-3, 4) if flow else range(4)
    tables = {}
    for v, es in enumerate(incident):
        signs = tuple(1 if edges[e][1] == v else -1 for e in es)
        rows = {}
        for row in product(domain, repeat=len(es)):
            if flow:
                valid = sum(s * x for s, x in zip(signs, row)) == 0
            else:
                valid = proper_at_vertex(row)
            if valid:
                rows[row] = 0  # A single vertex has no internal edges.
        tables[v] = tuple(es), rows

    for i, j, k in steps:
        tables[k] = merge(tables.pop(i), tables.pop(j))
    # Each connected component now has empty boundary.
    return sum(rows[()] for _, rows in tables.values())


def check(w):
    n = w["vertex_count"]
    edges = w["oriented_edges"]
    if type(n) is not int or n < 0:
        return False, "The vertex count is invalid."

    incident = [[] for _ in range(n)]
    seen = set()
    for e, pair in enumerate(edges):
        if (not isinstance(pair, list) or len(pair) != 2
                or any(type(v) is not int or not 0 <= v < n for v in pair)):
            return False, f"Edge {e} has invalid endpoints."
        a, b = pair
        key = min(a, b), max(a, b)
        if a == b or key in seen:
            return False, f"Edge {e} violates simplicity."
        seen.add(key)
        incident[a].append(e)
        incident[b].append(e)

    for v, es in enumerate(incident):
        if len(es) != 3:
            return False, f"Vertex {v} has degree {len(es)} rather than three."
    for e, (a, b) in enumerate(edges):
        if is_bridge(e, edges, incident):
            return False, f"Deleting edge {a}--{b} disconnects its endpoints."

    steps = merge_order(incident)
    r = exact_minimum(edges, incident, steps, flow=False)
    rf = exact_minimum(edges, incident, steps, flow=True)
    refutes = rf > r
    relation = ">" if refutes else "<="
    reason = f"The simple bridgeless cubic graph has r_f(G) = {rf} {relation} {r} = r(G)"

    # Audit the search output separately; none of it constrained either minimum.
    colours = w["edge_colours_in_order_0_means_deleted"]
    if not (len(colours) == len(edges)
            and all(type(c) is int and 0 <= c <= 3 for c in colours)
            and all(proper_at_vertex(colours[e] for e in es) for es in incident)):
        reason += "; the supplied partial colouring is invalid"
    elif colours.count(0) != w["resistance"]:
        reason += "; the supplied colouring deletes a different number of edges than claimed"
    if w["resistance"] != r:
        reason += "; the claimed resistance is incorrect"
    if w["certified_flow_resistance_lower_bound"] > rf:
        reason += "; the claimed flow lower bound is incorrect"
    return refutes, reason + "."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
