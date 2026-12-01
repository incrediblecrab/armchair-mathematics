```python
import json
import time
from collections import deque

DEADLINE = int(time.monotonic()) + 840


class TimeLimit(Exception):
    pass


def check_time():
    if int(time.monotonic()) >= DEADLINE:
        raise TimeLimit


def cycle_ray(s, n):
    # By rotation it suffices to search from vertex 0 on the n-cycle.
    def distance(j):
        j %= n
        return min(j, n - j)

    edges = []
    a = None
    for y in range(n):
        check_time()
        edges.append([y, (y + 1) % n])
        dy = distance(y)
        if dy == s:
            # One attained count would fix c, ruling out a ray on this graph.
            return None
        if dy == s - 1:
            count = (distance(y - 1) == dy) + (distance(y + 1) == dy)
            if a is not None and count != a:
                return None
            a = count

    # Strict printed reading: an empty distance-s layer imposes no
    # condition on c. In particular, do not impose c <= k.
    if a is None:
        a = 0
    return {
        "vertices": list(range(n)),
        "edges": edges,
        "s": s,
        "k": 2,
        "a": a,
        "c": {"all_integers_at_least": max(2, a)},
        "girth": n,
        "diameter": n // 2,
    }


def bfs(adj, source, omitted_edge=None):
    distances = {source: 0}
    queue = deque([source])
    while queue:
        check_time()
        u = queue.popleft()
        for v in adj[u]:
            check_time()
            if omitted_edge == (u, v) or omitted_edge == (v, u):
                continue
            if v not in distances:
                distances[v] = distances[u] + 1
                queue.append(v)
    return distances


def verify(w):
    # Use only the explicit graph, not cycle symmetry or distance formulas.
    s, k, a = w["s"], w["k"], w["a"]
    lo = w["c"]["all_integers_at_least"]
    if any(type(t) is not int for t in (s, k, a, lo)):
        return False
    if s < 2 or k < 2 or a < 0 or lo < max(2, a):
        return False

    adj = {v: set() for v in w["vertices"]}
    if not adj or len(adj) != len(w["vertices"]):
        return False
    for u, v in w["edges"]:
        check_time()
        if u not in adj or v not in adj or u == v or v in adj[u]:
            return False
        adj[u].add(v)
        adj[v].add(u)
    if max(map(len, adj.values())) != k:
        return False

    # A shortest cycle through an edge consists of that edge and a
    # shortest path between its endpoints after its removal.
    girth = None
    for u, v in w["edges"]:
        check_time()
        alternate = bfs(adj, u, (u, v)).get(v)
        if alternate is not None:
            length = alternate + 1
            girth = length if girth is None else min(girth, length)
    if girth not in (2 * s - 1, 2 * s) or girth != w["girth"]:
        return False

    diameter = 0
    for x in adj:
        check_time()
        d = bfs(adj, x)
        if len(d) != len(adj):
            return False
        for y, dy in d.items():
            check_time()
            diameter = max(diameter, dy)
            if dy == s:
                return False  # A finite count cannot equal every c in the ray.
            if dy == s - 1 and sum(d[z] == s - 1 for z in adj[y]) != a:
                return False

    # For every integer B >= 0, choose c = lo + k*B. Then
    # diameter*c - k*B = diameter*lo + k*(diameter-1)*B > 0.
    # Such B dominate every proposed finite real constant at this fixed s.
    return (diameter == w["diameter"] and
            diameter * lo > 0 and k * (diameter - 1) >= 0)


def main():
    s = 3
    completed = []

    def result(status, note, witness=None):
        cases = "; ".join(completed) or "none"
        return {
            "status": status,
            "checked": f"s={s}, k=2; completed fixed-graph unbounded-c tests: {cases}",
            "witness": witness,
            "note": note,
        }

    try:
        # At fixed s=3 start with the minimum k. A connected graph of
        # maximum degree two containing a cycle is exactly that cycle.
        # Try the cheaper odd cycle before the reported even-cycle case.
        for n in (2 * s - 1, 2 * s):
            check_time()
            w = cycle_ray(s, n)
            if w is None:
                completed.append(f"C{n} (no admissible unbounded c ray)")
                continue
            if not verify(w):
                return result("error", f"Independent verification failed for C{n}.")
            lo = w["c"]["all_integers_at_least"]
            completed.append(f"C{n}, a={w['a']}, every integer c >= {lo}")
            return result(
                "counterexample",
                f"No pair is at distance {s}, so c can grow without bound "
                f"and c*diameter/k is unbounded at fixed s={s}.",
                w,
            )
    except TimeLimit:
        return result("none_found", "The time limit interrupted the search.")
    return result("none_found", "Neither cycle yielded an admissible unbounded c ray.")


if __name__ == "__main__":
    print(json.dumps(main()))
```
