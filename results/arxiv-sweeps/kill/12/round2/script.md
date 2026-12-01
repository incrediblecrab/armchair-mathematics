```python
import time

START = time.monotonic()
SEARCH_END = START + 690
HARD_END = START + 875

import json
from collections import deque
from itertools import permutations
from math import factorial


# A and B have q vertices each. Each additional vertex is a singleton,
# joined to every vertex in the core parts named by its port string.
# Extra edges are given by zero-based indices among the singletons.
C4 = ((0, 1), (1, 2), (2, 3), (0, 3))
FAMILIES = (
    ("K(q,q,1)", "bipartite", ("AB",), ()),
    ("two-vertex separator", "cliques", ("AB", "AB"), ()),
    ("balanced bipartite edge switch", "bipartite", ("B", "B", "A", "A"), C4),
    ("asymmetric four-vertex separator", "cliques", ("AB", "B", "AB", "A"), C4),
    ("K(q,q,1,1)", "bipartite", ("AB", "AB"), ((0, 1),)),
)
PARAMETERS = (*range(2, 13), 16, 24, 32, 48, 64, 96, 128, 192, 256)
WORD_CAP = 180_000
coverage = {f[0]: [] for f in FAMILIES}


class Deadline(Exception):
    pass


class WordLimit(Exception):
    pass


def tick(end):
    if time.monotonic() >= end:
        raise Deadline("wall-time allocation exhausted")


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def template(family, q):
    _, mode, ports, edges = family
    m = 2 + len(ports)
    sizes = (q, q) + (1,) * len(ports)
    adj = [[False] * m for _ in range(m)]
    adj[0][0] = adj[1][1] = mode == "cliques"
    adj[0][1] = adj[1][0] = mode == "bipartite"
    for j, port in enumerate(ports, 2):
        for i, letter in enumerate("AB"):
            adj[i][j] = adj[j][i] = letter in port
    for i, j in edges:
        adj[i + 2][j + 2] = adj[j + 2][i + 2] = True

    # A true diagonal denotes a clique of DISTINCT vertices, not loops.
    for i, row in enumerate(adj):
        degree = sum(s for s, linked in zip(sizes, row) if linked) - int(row[i])
        require(2 * degree >= sum(sizes), "template violates the minimum degree")

    if mode == "bipartite":
        root = bytes((0, 1)) * q + bytes(range(2, m))
    else:
        root = bytes(q) + bytes((2,)) + bytes((1,)) * q + bytes(range(3, m))

    require(all(adj[c][root[i - 1]] for i, c in enumerate(root)),
            "root is not a Hamiltonian cycle word")
    require(tuple(root.count(c) for c in range(m)) == sizes, "wrong multiplicities")
    for c in (0, 1):
        positions = [i for i, letter in enumerate(root) if letter == c]
        require(all(b - a <= 2 for a, b in zip(positions, positions[1:])),
                "root does not provide the required label transpositions")
    return adj, root


def word_count(adj, q, end):
    """Count all oriented Hamiltonian type words by appending one letter."""
    m = len(adj)
    allowed = [tuple(i for i, ok in enumerate(row) if ok) for row in adj]
    allowed.append(tuple(range(m)))  # virtual predecessor of the first letter
    layer = {(0, 0, 0, m): 1}
    for _ in range(2 * q + m - 2):
        tick(end)
        nxt = {}
        for (a, b, mask, last), ways in layer.items():
            tick(end)
            for c in allowed[last]:
                if c == 0:
                    if a == q:
                        continue
                    key = (a + 1, b, mask, c)
                elif c == 1:
                    if b == q:
                        continue
                    key = (a, b + 1, mask, c)
                else:
                    bit = 1 << (c - 2)
                    if mask & bit:
                        continue
                    key = (a, b, mask | bit, c)
                nxt[key] = nxt.get(key, 0) + ways
        layer = nxt
    return sum(layer.values())


def word_component(adj, root, end):
    """Exact component on oriented type words, with reversal free."""
    seen = {root}
    queue = deque([root])
    while queue:
        tick(end)
        w = queue.popleft()
        rev = w[::-1]
        if rev not in seen:
            seen.add(rev)
            queue.append(rev)
        for i in range(2, len(w)):
            tick(end)
            if adj[w[0]][w[i]]:
                # A left bite followed by free reversal. Reversal also lets
                # us read from the right, so these generate exactly the moves.
                v = w[i:][::-1] + w[:i]
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        if len(seen) > WORD_CAP:
            raise WordLimit("component word cap reached")
    return seen


# Why comparing the two word counts decides LABELLED connectivity:
# On a Hamiltonian cycle, the k=n bite followed by reversal rotates the
# ordering by one place. Rotate the root to put two successive occurrences
# of the same core type at the front, at distance 1 or 2 from each other.
# Reverse the prefix ending at the second occurrence by a k=3 or k=4 bite:
# its pivot follows the second occurrence, so is also adjacent to the first.
# This swaps just those two labels. The result is still a cycle (the labels
# are twins), so rotate back. These swaps generate S_q independently on A
# and B. Thus every labelling of the root is reachable. Each word move
# transports labellings bijectively to the next fibre. Consequently each
# reached word contributes exactly (q!)^2 oriented labelled states, and
# dividing by two counts paths modulo reversal, even for palindromic words.


def explicit_graph(family, q, end):
    """Independent construction on actual vertices; do not use the type matrix."""
    _, mode, ports, edges = family
    colors = (0,) * q + (1,) * q + tuple(range(2, 2 + len(ports)))
    n = len(colors)
    g = [bytearray(n) for _ in range(n)]
    for v in range(n):
        tick(end)
        for u in range(v):
            tick(end)
            if v < 2 * q:
                same = (u < q) == (v < q)
                linked = same if mode == "cliques" else not same
            elif u < 2 * q:
                linked = ("A" if u < q else "B") in ports[v - 2 * q]
            else:
                linked = (u - 2 * q, v - 2 * q) in edges
            if linked:
                g[u][v] = g[v][u] = 1
    require(all(2 * sum(row) >= n for row in g), "explicit degree check failed")
    return g, colors


def lift(word, q):
    used = [0, 0]
    p = []
    for c in word:
        if c < 2:
            p.append(c * q + used[c])
            used[c] += 1
        else:
            p.append(2 * q + c - 2)
    return tuple(p)


def literal_moves(path, g, end):
    """Definition on vertex orderings, reading separately from both ends."""
    yield path[::-1]
    for read in (path, path[::-1]):
        for k in range(3, len(read) + 1):
            tick(end)
            if g[read[0]][read[k - 1]]:
                yield read[k - 2::-1] + read[k - 1:]


def small_check(family, q, root, total, reached, end):
    g, _ = explicit_graph(family, q, end)
    count = 0
    for p in permutations(range(len(g))):
        tick(end)
        if all(g[u][v] for u, v in zip(p, p[1:])):
            count += 1
    p = lift(root, q)
    seen = {p}
    todo = [p]
    while todo:
        tick(end)
        for r in literal_moves(todo.pop(), g, end):
            if r not in seen:
                seen.add(r)
                todo.append(r)
    fibre = factorial(q) ** 2
    require((count, len(seen)) == (total * fibre, reached * fibre),
            "smallest member disagrees with direct labelled enumeration")


def outside_path(g, colors, closed, end):
    # Enumerate just one actual labelling per word; no path-count formula
    # or word-transition code is needed to find the opposite witness.
    pools = [[] for _ in range(max(colors) + 1)]
    for v, c in enumerate(colors):
        pools[c].append(v)
    path = []
    word = bytearray()

    def visit():
        tick(end)
        if len(path) == len(g):
            return tuple(path) if bytes(word) not in closed else None
        for c, pool in enumerate(pools):
            if pool and (not path or g[path[-1]][pool[-1]]):
                path.append(pool.pop())
                word.append(c)
                result = visit()
                word.pop()
                pool.append(path.pop())
                if result is not None:
                    return result
        return None

    return visit()


def verify_cut(family, q, root, closed, total, end):
    g, colors = explicit_graph(family, q, end)
    a = lift(root, q)
    b = outside_path(g, colors, closed, end)
    require(b is not None, "no valid path found outside proposed cut")
    for p in (a, b):
        require(sorted(p) == list(range(len(g))) and
                all(g[u][v] for u, v in zip(p, p[1:])), "invalid witness path")
    require(bytes(colors[v] for v in a) in closed and
            bytes(colors[v] for v in b) not in closed, "cut does not separate paths")

    # Verify a closed cut, not just another comparison of counts. Within
    # each word all lifts are equivalent under actual graph automorphisms.
    for w in closed:
        tick(end)
        p = lift(w, q)
        for r in literal_moves(p, g, end):
            tick(end)
            require(bytes(map(colors.__getitem__, r)) in closed,
                    "a literal backbite or reversal escapes the proposed cut")

    name, mode, ports, edges = family
    fibre = factorial(q) ** 2
    return {
        "family": name, "q": q,
        "core": ("complete bipartite A,B" if mode == "bipartite"
                 else "two disjoint cliques A,B"),
        "labels": "A=0..q-1, B=q..2q-1, singleton j=2q+j",
        "singleton_core_neighbors": ports,
        "edges_among_singleton_indices": edges,
        "paths": [a, b],
        "first_component_paths_mod_reversal": len(closed) * fibre // 2,
        "total_paths_mod_reversal": total * fibre // 2,
    }


def checked():
    cases = []
    for name, mode, ports, edges in FAMILIES:
        qs = coverage[name]
        if qs:
            core = "K(q,q)" if mode == "bipartite" else "two disjoint q-cliques"
            cases.append(f"{name}: core={core}, singleton ports={ports}, "
                         f"singleton edges={edges} (zero-based), q={qs}")
    return "; ".join(cases) if cases else "No completed family members"


def search():
    for index, family in enumerate(FAMILIES):
        now = time.monotonic()
        if now >= SEARCH_END:
            break
        end = now + (SEARCH_END - now) / (len(FAMILIES) - index)
        for q in PARAMETERS:
            try:
                tick(end)
                adj, root = template(family, q)
                total = word_count(adj, q, end)
                closed = word_component(adj, root, end)
            except (Deadline, WordLimit):
                # No decision, and no coverage credit, for a truncated case.
                break
            require(0 < len(closed) <= total, "inconsistent exact word counts")
            if q == PARAMETERS[0]:
                small_check(family, q, root, total, len(closed), HARD_END)
            if len(closed) < total:
                witness = verify_cut(family, q, root, closed, total, HARD_END)
                coverage[family[0]].append(q)
                return "counterexample", witness, "A verified backbite-closed cut separates the two paths."
            coverage[family[0]].append(q)
            del closed
    return "none_found", None, "Every listed member was connected; unfinished members are excluded."


if __name__ == "__main__":
    try:
        status, witness, note = search()
    except Exception as exc:
        status, witness, note = "error", None, f"Search stopped: {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": checked(), "witness": witness, "note": note}))
```
