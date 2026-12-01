```python
import sys
import time

sys.dont_write_bytecode = True
DEADLINE = time.monotonic() + 875

import json
from collections import deque
from functools import lru_cache
from itertools import combinations


class TimeLimit(Exception):
    pass


class Found(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def triangle(a, b, c):
    """Return -1 for impossible distances, 0 for collinear, 1 otherwise."""
    lo, hi = abs(a - b), a + b
    if not lo <= c <= hi:
        return -1
    return int(lo < c < hi)


@lru_cache(maxsize=None)
def profiles(d, cap):
    # Fix a diametral path p[0],...,p[d]. Its subpath distances are j-i.
    # A profile lists the distances from one outside vertex to this path.
    result = []
    prefix = []

    def extend(cost):
        check_time()
        j = len(prefix)
        if j == d + 1:
            result.append((cost, tuple(prefix)))
            return

        lo, hi = 1, d
        if prefix:
            lo, hi = max(lo, prefix[-1] - 1), min(hi, prefix[-1] + 1)
        for h in range(lo, hi + 1):
            new_cost = cost
            for i, a in enumerate(prefix):
                charge = triangle(a, h, j - i)
                if charge < 0 or new_cost + charge > cap:
                    break
                new_cost += charge
            else:
                prefix.append(h)
                extend(new_cost)
                prefix.pop()

    extend(0)
    return tuple(sorted(result))


def realize(matrix):
    """Return the unit-edge graph if it realizes this metric and is 2-connected."""
    n = len(matrix)
    adj = [[j for j, h in enumerate(row) if h == 1] for row in matrix]
    if any(len(ns) < 2 for ns in adj):
        return None

    # Triangle inequalities already exclude shortcuts. Descent by one at
    # each step is necessary and sufficient for a path of the claimed length.
    for i, row in enumerate(matrix):
        for j, h in enumerate(row):
            if h > 1 and not any(matrix[k][j] == h - 1 for k in adj[i]):
                return None

    masks = [sum(1 << j for j in ns) for ns in adj]
    for cut in range(n):
        live = ((1 << n) - 1) ^ (1 << cut)
        seen = pending = live & -live
        while pending:
            bit = pending & -pending
            pending ^= bit
            new = masks[bit.bit_length() - 1] & live & ~seen
            pending |= new
            seen |= new
        if seen != live:
            return None

    return [[i, j] for i, ns in enumerate(adj) for j in ns if i < j]


def independently_verify(w):
    # Use only the reported edge list, not the search matrix or triangle helper.
    n = w["n"]
    if not 8 <= n <= 30:
        return False
    adj = [set() for _ in range(n)]
    for u, v in w["edges"]:
        if not 0 <= u < v < n or v in adj[u]:
            return False
        adj[u].add(v)
        adj[v].add(u)

    def bfs(start, removed=None):
        dist = [-1] * n
        dist[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v != removed and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        return dist

    dist = [bfs(i) for i in range(n)]
    if any(-1 in row for row in dist):
        return False
    for cut in range(n):
        if bfs(1 if cut == 0 else 0, cut).count(-1) != 1:
            return False

    diameter = max(map(max, dist))
    count = 0
    for i, j, k in combinations(range(n), 3):
        a, b, c = sorted((dist[i][j], dist[j][k], dist[k][i]))
        count += (a + b > c)
    return (diameter == w["diameter"] and diameter >= 4
            and count == w["non_collinear_triples"] and count < 2 * (n - 4))


def search_case(n, d, progress):
    check_time()
    p = d + 1
    m = n - p
    budget = 2 * (n - 4) - 1

    # The m profile costs count disjoint triples. At least one profile in
    # a counterexample must therefore cost at most floor(budget/m).
    cheap = profiles(d, budget // m)
    if not cheap:
        return
    base = cheap[0][0]
    slack = budget - m * base
    types = profiles(d, base + slack)

    matrix = [[0] * n for _ in range(n)]
    for i in range(p):
        for j in range(p):
            matrix[i][j] = abs(i - j)
    type_of = [-1] * n

    @lru_cache(maxsize=4096)
    def pair_choices(s, t):
        # Choosing the distance between two outside vertices settles all
        # triples containing that pair and one path vertex.
        choices = []
        for h in range(1, d + 1):
            cost = 0
            for a, b in zip(types[s][1], types[t][1]):
                charge = triangle(a, b, h)
                if charge < 0 or cost + charge > slack:
                    break
                cost += charge
            else:
                choices.append((cost, h))
        return sorted(choices)

    def vertex(v, first_type, left):
        check_time()
        if v == n:
            edges = realize(matrix)
            if edges is not None:
                w = {"n": n, "edges": edges, "diameter": d,
                     "non_collinear_triples": budget - left}
                if not independently_verify(w):
                    raise RuntimeError("independent edge-list verification disagreed")
                progress[0] += 1
                raise Found(w)
            progress[0] += 1
            return

        # Relabeling the outside vertices allows nondecreasing profile order.
        for t in range(first_type, len(types)):
            cost, profile = types[t]
            extra = cost - base
            if extra > left:
                break
            type_of[v] = t
            for i, h in enumerate(profile):
                matrix[i][v] = matrix[v][i] = h
            link(v, p, t, left - extra)

    def link(v, j, t, left):
        check_time()
        if j == v:
            vertex(v + 1, t, left)
            return
        for cost, h in pair_choices(type_of[j], t):
            if cost > left:
                break
            remaining = left - cost
            # This last side settles each all-outside triple i < j < v once.
            for i in range(p, j):
                charge = triangle(matrix[i][j], matrix[i][v], h)
                if charge < 0 or charge > remaining:
                    break
                remaining -= charge
            else:
                matrix[j][v] = matrix[v][j] = h
                link(v, j + 1, t, remaining)

    vertex(p, 0, slack)


def main():
    n, d = 8, 4
    progress = [0]
    status, witness, complete = "none_found", None, False
    try:
        # Each internal distance layer from a diametral endpoint separates
        # the endpoints, so 2-connectivity requires at least two vertices in
        # each such layer: n >= 2 + 2(d-1). Try smaller orders first, then
        # fewer outside vertices first within each order.
        for n in range(8, 31):
            for d in range(n // 2, 3, -1):
                progress[0] = 0
                search_case(n, d, progress)
        complete = True
        note = "Every feasible order and diameter was exhausted or excluded by an exact lower bound."
    except TimeLimit:
        note = "The search stopped at its wall-time cutoff before exhausting the current case."
    except Found as hit:
        status, witness = "counterexample", hit.args[0]
        note = "Independent reconstruction from the zero-based edge list verified the counterexample."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    if complete:
        checked = "All 2-connected simple undirected graphs with 8 <= n <= 30 and diameter >= 4."
    else:
        checked = (f"All eligible graphs with 8 <= order < {n}; at order {n}, all "
                   f"diameters {d} < D <= {n // 2}; at (order, diameter) = "
                   f"({n}, {d}), the first {progress[0]} complete candidate "
                   "distance matrices in the script's depth-first order.")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
