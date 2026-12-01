```python
import time
import json
from itertools import combinations

DEADLINE = time.monotonic() + 870  # Leave time to emit the bounded-size result.


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def lobe_edges():
    # In K3,3 with sides {0,1,2} and {3,4,5}, subdivide 0-3 and 0-4.
    # A two-vertex set covering all six original vertices needs outside
    # help at both subdivision vertices. Pair two such arms to limit that help.
    arm = [(0, 6), (6, 3), (0, 7), (7, 4), (0, 5),
           (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    return ([(s + u, s + v) for s in (1, 9) for u, v in arm]
            + [(0, 7), (0, 15), (8, 16)])  # Vertex 0 is the lobe root.


def lobe_costs(edges):
    # Minimum internal selections indexed by (root selected, parent selected).
    closed = [1 << v for v in range(17)]
    for u, v in edges:
        closed[u] |= 1 << v
        closed[v] |= 1 << u
    nonroot = (1 << 17) - 2
    cost = [[None, None], [None, None]]
    for k in range(18):
        for d in combinations(range(17), k):
            tick()
            covered = 0
            for v in d:
                covered |= closed[v]
            if (covered & nonroot) != nonroot:
                continue
            row = cost[int(0 in d)]
            if row[1] is None:
                row[1] = k
            if covered & 1 and row[0] is None:
                row[0] = k
        if all(None not in row for row in cost):
            return cost
    raise ValueError("incomplete lobe cost table")


def cores():
    # No exhaustive order cutoff was reported. Search one representative
    # per subcubic core tree through four vertices, in increasing graph order.
    for c in range(5):
        yield ("P" + str(c) if c else "empty", c,
               [(v - 1, v) for v in range(1, c)])
    yield "claw", 4, [(0, 1), (0, 2), (0, 3)]


def build(c, links, lobe):
    tree = [[] for _ in range(c)] if c else [[1], [0]]
    for u, v in links:
        tree[u].append(v)
        tree[v].append(u)
    for u in range(c):
        while len(tree[u]) < 3:
            tree[u].append(len(tree))
            tree.append([u])

    n = len(tree)
    edges = [(u, v) for u, adj in enumerate(tree) for v in adj if u < v]
    blocks = [list(range(c))]
    for root in range(c, len(tree)):
        labels = [root] + list(range(n, n + 16))
        n += 16
        edges.extend((labels[u], labels[v]) for u, v in lobe)
        blocks.append(labels)
    return tree, {"n": n, "edges": edges}, blocks


def neighborhoods(graph):
    # Strict domain: nonempty, connected, simple, undirected, three distinct
    # neighbors per vertex. Bridges are allowed. D need not dominate itself.
    n = graph["n"]
    if n < 1:
        raise ValueError("empty candidate")
    closed = [{v} for v in range(n)]
    for u, v in graph["edges"]:
        tick()
        if not (0 <= u < n and 0 <= v < n) or v in closed[u]:
            raise ValueError("invalid endpoint, loop, or repeated undirected edge")
        closed[u].add(v)
        closed[v].add(u)
    if any(len(s) != 4 for s in closed):
        raise ValueError("candidate is not cubic")
    seen, stack = {0}, [0]
    while stack:
        tick()
        new = closed[stack.pop()] - seen
        stack.extend(new)
        seen.update(new)
    if len(seen) != n:
        raise ValueError("candidate is disconnected")
    return closed


def has_small_dominating_set(tree, c, cost, limit):
    # Fix all core and root bits. Each lobe then has just one boundary
    # condition, so its exact minimum can be added independently.
    for mask in range(1 << len(tree)):
        tick()
        pick = [(mask >> v) & 1 for v in range(len(tree))]
        if any(not pick[v] and not any(pick[w] for w in tree[v])
               for v in range(c)):
            continue
        size = sum(pick[:c]) + sum(cost[pick[r]][pick[tree[r][0]]]
                                   for r in range(c, len(tree)))
        if size <= limit:
            return True
    return False


def independent_lower_bound(graph, blocks):
    # Use only the explicit graph and a proposed partition, not the cost table
    # or the tree model. Every dominating D must hit every closed N[v].
    # If N[v] lies in B, then D intersect B must itself hit N[v]. Summing
    # the independently enumerated minima on disjoint blocks cannot overcount.
    closed = neighborhoods(graph)
    if sorted(v for b in blocks for v in b) != list(range(graph["n"])):
        raise ValueError("verification blocks do not partition the graph")

    def minimum(block):
        inside = set(block)
        required = [closed[v] for v in block if closed[v] <= inside]
        for k in range(len(block) + 1):
            for d in combinations(block, k):
                tick()
                if all(not s.isdisjoint(d) for s in required):
                    return k
        raise ValueError("even the whole block failed to hit an internal neighborhood")

    return sum(minimum(b) for b in blocks)


def search():
    done = []

    def result(status, witness, note):
        checked = ("One graph per listed core, filling each degree deficit to three "
                   "with a bridge to the root of a fresh lobe_edges() copy; "
                   "empty means two lobes joined at their roots. Completed: "
                   + ("; ".join(done) if done else "none"))
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        lobe = lobe_edges()
        cost = lobe_costs(lobe)
        for name, c, links in cores():
            tick()
            tree, graph, blocks = build(c, links, lobe)
            neighborhoods(graph)
            n = graph["n"]
            limit = (n + 2) // 3
            label = f"{name} (n={n})"
            if has_small_dominating_set(tree, c, cost, limit):
                done.append(label)
                continue
            lower = independent_lower_bound(graph, blocks)
            if lower <= limit:
                raise ValueError("independent verification did not certify the refutation")
            done.append(label)
            return result("counterexample", graph,
                          f"Disjoint closed-neighborhood constraints require at least "
                          f"{lower} selected vertices, exceeding the allowed {limit}.")
        return result("none_found", None, "Every completed candidate met the conjectured bound.")
    except TimeLimit:
        return result("none_found", None, "The time limit was reached without a verified counterexample.")
    except ValueError as exc:
        return result("error", None, f"Search stopped: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
