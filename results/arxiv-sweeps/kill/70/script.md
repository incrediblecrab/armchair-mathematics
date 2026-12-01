```python
import sys
import time

sys.dont_write_bytecode = True
DEADLINE = time.monotonic() + 875

import json
from itertools import combinations, product


class TimeUp(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ValueError(message)


COLOURS = (1, 2, 3)
NONZERO = (1, -1, 2, -2, 3, -3)


# Strict reading: disconnected graphs are allowed, and no girth or cyclic
# connectivity condition is imposed. Both minima add over components, so a
# connected counterexample suffices. Signed values allow any fixed orientation.
def cores(n):
    """Stream connected simple cubic graphs in BFS discovery labellings."""
    degree = [0] * n
    edges = []

    def visit(i, fresh):
        poll()
        if i == n:
            if fresh == n:
                yield tuple(edges)
            return
        if i == fresh:
            return

        need = 3 - degree[i]
        old = [v for v in range(i + 1, fresh) if degree[v] < 3]
        # Previously unseen neighbours can always be numbered consecutively.
        for k in range(max(0, need - (n - fresh)), min(need, len(old)) + 1):
            for chosen in combinations(old, k):
                poll()
                end = fresh + need - k
                neighbours = chosen + tuple(range(fresh, end))
                for v in neighbours:
                    edges.append((i, v))
                    degree[v] += 1
                yield from visit(i + 1, end)
                for v in neighbours:
                    edges.pop()
                    degree[v] -= 1

    yield from visit(0, 1)


def circulation_matrix(n, edges):
    # The first edge entering each non-root vertex gives a spanning tree.
    # Each column sets one chord to 1, the other chords to 0, and solves
    # conservation from leaves to root. Thus chord values parametrize ALL flows.
    parent_edge = [-1] * n
    for i, (_, v) in enumerate(edges):
        if parent_edge[v] < 0:
            parent_edge[v] = i
    require(-1 not in parent_edge[1:], "invalid discovery tree")
    tree = set(parent_edge[1:])
    chords = [i for i in range(len(edges)) if i not in tree]
    rows = [[0] * len(chords) for _ in edges]
    for j, i in enumerate(chords):
        poll()
        u, v = edges[i]
        balance = [0] * n
        balance[u], balance[v] = -1, 1
        rows[i][j] = 1
        for v in range(n - 1, 0, -1):
            e = parent_edge[v]
            rows[e][j] = -balance[v]
            balance[edges[e][0]] += balance[v]
    # An edge is a bridge iff it lies on no fundamental cycle.
    return rows if all(any(row) for row in rows) else None


def resistance(n, edges):
    m = len(edges)
    for k in range(m + 1):
        poll()
        for deleted in combinations(range(m), k):
            poll()
            colour = [-1] * m
            for i in deleted:
                colour[i] = 0
            used = [set() for _ in range(n)]

            def paint():
                poll()
                best, options = -1, ()
                for i, (u, v) in enumerate(edges):
                    if colour[i] != -1:
                        continue
                    opts = tuple(c for c in COLOURS
                                 if c not in used[u] and c not in used[v])
                    if not opts:
                        return False
                    if best < 0 or len(opts) < len(options):
                        best, options = i, opts
                if best < 0:
                    return True
                u, v = edges[best]
                for c in options:
                    colour[best] = c
                    used[u].add(c)
                    used[v].add(c)
                    if paint():
                        return True
                    used[u].remove(c)
                    used[v].remove(c)
                    colour[best] = -1
                return False

            if paint():
                return k, colour
    raise ValueError("deleting every edge should permit a colouring")


def has_core_flow(rows, limit):
    choices = NONZERO + ((0,) if limit else ())
    for chords in product(choices, repeat=len(rows[0])):
        poll()
        if chords.count(0) > limit:
            continue
        zeros = 0
        for row in rows:
            x = sum(a * b for a, b in zip(row, chords))
            zeros += (x == 0)
            if abs(x) > 3 or zeros > limit:
                break
        else:
            return True
    return False


# Replace each edge by a chain of t diamonds (K4 minus an edge), with t+1
# connector edges. This preserves simplicity, cubicity and bridgelessness:
# internal edges lie on triangles, and a core cycle lifts through its chains.
#
# Resistance is unchanged. Across an intact diamond the connector colours
# agree: each colour has four incidences inside, so its boundary count is even.
# Discarding core edges whose chains suffered deletions therefore gives a
# proper partial core colouring with no more deletions. The reverse extension
# with exactly one deletion per missing core edge is implemented in lift().
#
# Conservation forces all connectors in a chain to carry the same signed x.
# For the reverse direction, check that each x, INCLUDING zero, can traverse
# a diamond without an internal zero. Thus flow resistance scales by t+1.
def check_diamond_routing():
    for x in range(-3, 4):
        for y, h in product(NONZERO, repeat=2):
            poll()
            z = x - y
            # Split x into y,z; send h from the y branch to the z branch.
            if all(a in NONZERO for a in (z, y - h, z + h)):
                break
        else:
            raise ValueError("diamond routing identity failed")


def lift(n, edges, colour, t):
    full, partial, blocks = [], [], []
    used = [set() for _ in range(n)]
    for (u, v), c in zip(edges, colour):
        if c:
            used[u].add(c)
            used[v].add(c)

    for (u, v), c in zip(edges, colour):
        poll()
        wire = c
        if t and not c:
            # Leave only the last connector uncoloured.
            wire = next(x for x in COLOURS if x not in used[u])
            used[u].add(wire)
        prev = u
        for _ in range(t):
            a, b, h, d = range(n, n + 4)
            n += 4
            blocks.append((a, b, h, d))
            p, q = (x for x in COLOURS if x != wire)
            full.extend(((prev, a), (a, b), (a, h), (b, h), (b, d), (h, d)))
            partial.extend((wire, p, q, wire, q, p))
            prev = d
        full.append((prev, v))
        partial.append(c)
    return n, full, partial, blocks


def verify(n, edges, colour, k, blocks):
    """Independent check on the explicit graph, not the core flow matrix."""
    m = len(edges)
    require(len(colour) == m and colour.count(0) == k, "bad deletion count")
    adj = [[] for _ in range(n)]
    seen_edges = set()
    for i, (u, v) in enumerate(edges):
        poll()
        key = (min(u, v), max(u, v))
        require(0 <= u < n and 0 <= v < n and u != v and key not in seen_edges,
                "graph is not simple")
        seen_edges.add(key)
        adj[u].append((v, i))
        adj[v].append((u, i))
    for incident in adj:
        poll()
        require(len(incident) == 3, "graph is not cubic")
        cs = [colour[i] for _, i in incident if colour[i] != 0]
        require(all(c in (1, 2, 3) for c in cs) and len(cs) == len(set(cs)),
                "invalid partial colouring")

    for removed in range(-1, m):
        poll()
        reached, todo = {0}, [0]
        while todo:
            poll()
            for v, i in adj[todo.pop()]:
                if i != removed and v not in reached:
                    reached.add(v)
                    todo.append(v)
        require(len(reached) == n, "graph is disconnected or has a bridge")

    # Use blocks only as cut hints. Independently inspect their actual edges.
    # Summing the defining vertex equations on a set with one entering and
    # one leaving edge proves equality of those two integer variables.
    parent = list(range(m))

    def root(i):
        while parent[i] != i:
            poll()
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for block in blocks:
        poll()
        inside = set(block)
        entering, leaving = [], []
        for i, (u, v) in enumerate(edges):
            poll()
            if u not in inside and v in inside:
                entering.append(i)
            if u in inside and v not in inside:
                leaving.append(i)
        require(len(entering) == len(leaving) == 1, "invalid cut hint")
        parent[root(entering[0])] = root(leaving[0])

    # Keep EVERY original vertex equation and count EVERY original zero edge.
    rows = [{} for _ in range(n)]
    weight = [0] * m
    for i, (u, v) in enumerate(edges):
        poll()
        g = root(i)
        weight[g] += 1
        rows[u][g] = rows[u].get(g, 0) - 1
        rows[v][g] = rows[v].get(g, 0) + 1
    value = [None] * m

    def feasible(i, left):
        poll()
        while i < n:
            poll()
            total = unknown = 0
            for g, a in rows[i].items():
                if not a:
                    continue
                if value[g] is None:
                    group, coeff = g, a
                    unknown += 1
                else:
                    total += a * value[g]
            if unknown:
                break
            if total:
                return False
            i += 1
        if i == n:
            return True
        if unknown == 1:
            if (-total) % coeff:
                return False
            options = ((-total) // coeff,)
        else:
            options = range(-3, 4)
        for x in options:
            poll()
            cost = weight[group] if x == 0 else 0
            if abs(x) <= 3 and cost <= left:
                value[group] = x
                if feasible(i, left - cost):
                    return True
                value[group] = None
        return False

    # A verified upper bound r <= k and a verified lower bound r_f > k
    # independently refute the conjecture, without trusting core minimality.
    require(not feasible(0, k), "full graph admits a flow within the bound")


def search(runs):
    check_diamond_routing()
    # No previously checked order interval was reported. Exhaust small cores,
    # then test their structured enlargements rather than catalogue large
    # cubic graphs. Visit these layers in increasing explicit graph order.
    layers = sorted((n * (1 + 6 * t), n, t)
                    for n in (4, 6, 8, 10) for t in (0, 1, 2))
    for _, n, t in layers:
        poll()
        run = [n, t, 0, False]
        runs.append(run)
        for edges in cores(n):
            poll()
            rows = circulation_matrix(n, edges)
            if rows is None:
                continue
            k, colour = resistance(n, edges)
            # If k=0 the lift is properly coloured. Orient the cycles of
            # colours 1,2 with weight 1 and those of 2,3 with weight 2.
            # Their sum is a nowhere-zero integer flow of magnitude at most 3.
            if k and not has_core_flow(rows, k // (t + 1)):
                size, full, partial, blocks = lift(n, edges, colour, t)
                verify(size, full, partial, k, blocks)
                run[2] += 1
                return {
                    "vertex_count": size,
                    "oriented_edges": full,
                    "resistance": k,
                    "edge_colours_in_order_0_means_deleted": partial,
                    "certified_flow_resistance_lower_bound": k + 1,
                }
            run[2] += 1
        run[3] = True
    return None


def main():
    runs, witness = [], None
    try:
        witness = search(runs)
        if witness is None:
            status, note = "none_found", "The specified search layers were exhausted."
        else:
            status = "counterexample"
            note = "Direct integer conservation excludes every flow with at most the certified deletion count of zero edges."
    except TimeUp:
        status, note = "none_found", "The time guard stopped the search at the last fully checked prefix."
    except Exception as exc:
        status, note = "error", f"Search failed with {type(exc).__name__}: {exc}."

    checked = (
        "Layers (core order, diamonds per edge), in increasing lifted order; "
        "counts are prefixes of cores(n) after bridge filtering, with repeated "
        "BFS labellings counted and 'all' denoting exhaustion: "
        + ("; ".join(f"({n},{t}): {'all' if done else 'first'} {count}"
                     for n, t, count, done in runs) or "no layers")
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
