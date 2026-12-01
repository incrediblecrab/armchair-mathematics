```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
import random
from functools import lru_cache
from itertools import combinations_with_replacement, islice, permutations

deadline = START + 800  # Reserve time for independent verification and output.
MAX_ORDER = 96
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeLimit(Exception):
    pass


class CheckError(Exception):
    pass


def poll():
    if time.monotonic() >= deadline:
        raise TimeLimit


# Strict reading: edge IDs distinguish parallel edges. Only local bijections
# are required; adjacent vertices may use the same target star. There is no
# surjectivity, connectedness, bridgelessness, or perfect-matching requirement.
H = []
for a in (1, 4, 7):
    H.extend([(0, a), (a, a + 1), (a, a + 2),
              (a + 1, a + 2), (a + 1, a + 2)])

ROWS = []
for v in range(10):
    ROWS.extend(permutations(i for i, edge in enumerate(H) if v in edge))
FULL = (1 << len(ROWS)) - 1
SUP = [[0] * 15 for _ in range(3)]
for i, row in enumerate(ROWS):
    for p, c in enumerate(row):
        SUP[p][c] |= 1 << i


@lru_cache(maxsize=8192)
def compatible(rows, p, q):
    """Rows at the other endpoint compatible on this individual edge."""
    result = 0
    for c in range(15):
        if rows & SUP[p][c]:
            result |= SUP[q][c]
    return result


def incidence(n, edges):
    if type(n) is not int or n < 0:
        raise CheckError("Invalid vertex count")
    if n > MAX_ORDER:
        raise CheckError("Supplied graph exceeds the script's order budget")
    if not isinstance(edges, (tuple, list)) or 2 * len(edges) != 3 * n:
        raise CheckError("Edge count is incompatible with cubicity")
    inc = [[] for _ in range(n)]
    for e, pair in enumerate(edges):
        poll()
        if not isinstance(pair, (tuple, list)) or len(pair) != 2:
            raise CheckError("Invalid edge record")
        u, v = pair
        if (type(u) is not int or type(v) is not int or
                not (0 <= u < n and 0 <= v < n) or u == v):
            raise CheckError("Invalid endpoint or loop")
        inc[u].append(e)
        inc[v].append(e)
    if any(len(s) != 3 for s in inc):
        raise CheckError("Graph is not cubic")
    return inc


def colorable(n, edges):
    inc = incidence(n, edges)
    if not n:
        return True
    adj = [[] for _ in inc]
    for e, (u, v) in enumerate(edges):
        poll()
        p, q = inc[u].index(e), inc[v].index(e)
        adj[u].append((v, e, p, q))
        adj[v].append((u, e, q, p))

    # The preimage of a target cycle has degree zero or two everywhere,
    # including for a two-edge cycle. Thus a source bridge must map to a
    # target bridge. Skip the parent edge ID, not the parent vertex.
    tin = [-1] * n
    bridges = set()
    clock = 0

    def visit(u, parent_edge):
        nonlocal clock
        poll()
        tin[u] = low = clock
        clock += 1
        for v, e, _, _ in adj[u]:
            if e == parent_edge:
                continue
            if tin[v] == -1:
                child = visit(v, e)
                if child > tin[u]:
                    bridges.add(e)
                low = min(low, child)
            else:
                low = min(low, tin[v])
        return low

    for u in range(n):
        poll()
        if tin[u] == -1:
            visit(u, -1)

    domains = [FULL] * n
    anchor = min(bridges) if bridges else 0
    for e in bridges | {anchor}:
        poll()
        # Under arm permutations, side swaps and double-edge swaps, the
        # three edge orbits have representatives 0 (bridge), 1 and 3.
        if e == anchor:
            colors = (0,) if bridges else (0, 1, 3)
        else:
            colors = (0, 5, 10)
        for u in edges[e]:
            mask = 0
            for c in colors:
                mask |= SUP[inc[u].index(e)][c]
            domains[u] &= mask

    def solve(d, pending):
        poll()
        while pending:
            poll()
            u = pending.pop()
            if not d[u]:
                return False
            for v, _, p, q in adj[u]:
                keep = d[v] & compatible(d[u], p, q)
                if not keep:
                    return False
                if keep != d[v]:
                    d[v] = keep
                    pending.append(v)

        u = min((v for v in range(n) if d[v] & (d[v] - 1)),
                key=lambda v: popcount(d[v]), default=-1)
        if u == -1:
            # Decode and check the positive assignment, including parallel
            # edges between vertices that have more than one shared edge.
            rows = [ROWS[m.bit_length() - 1] for m in d]
            for e, (v, w) in enumerate(edges):
                poll()
                if rows[v][inc[v].index(e)] != rows[w][inc[w].index(e)]:
                    raise CheckError("Inconsistent positive assignment")
            return True

        choices = d[u]
        while choices:
            poll()
            bit = choices & -choices
            choices ^= bit
            child = d.copy()
            child[u] = bit
            if solve(child, [u]):
                return True
        return False

    return solve(domains, list(range(n)))


def direct_refutation(n, edges):
    """Independent edge-variable solver; no bridge or symmetry restrictions."""
    target = [(0, 1), (1, 2), (1, 3), (2, 3), (2, 3),
              (0, 4), (4, 5), (4, 6), (5, 6), (5, 6),
              (0, 7), (7, 8), (7, 9), (8, 9), (8, 9)]
    triples = []
    for v in range(10):
        star = [1 << e for e, (a, b) in enumerate(target) if v == a or v == b]
        for x in star:
            for y in star:
                for z in star:
                    if x != y and y != z and z != x:
                        triples.append((x, y, z))

    if type(n) is not int or n < 0:
        raise CheckError("Verifier rejected the order")
    for a, b in edges:
        poll()
        if type(a) is not int or type(b) is not int or not (0 <= a < n and
                0 <= b < n and a != b):
            raise CheckError("Verifier rejected an edge")
    constraints = []
    for v in range(n):
        poll()
        ids = tuple(e for e, (a, b) in enumerate(edges) if v == a or v == b)
        if len(ids) != 3:
            raise CheckError("Verifier rejected a vertex degree")
        constraints.append(ids)

    splits = []

    def refute(d):
        poll()
        changed = True
        while changed:
            poll()
            changed = False
            for a, b, c in constraints:
                poll()
                da, db, dc = d[a], d[b], d[c]
                sa = sb = sc = 0
                for x, y, z in triples:  # Exactly 60 constant-size rows.
                    if da & x and db & y and dc & z:
                        sa |= x
                        sb |= y
                        sc |= z
                if not sa:
                    return  # A directly checkable contradiction leaf.
                if (sa, sb, sc) != (da, db, dc):
                    d[a], d[b], d[c] = sa, sb, sc
                    changed = True

        e = min((i for i, m in enumerate(d) if popcount(m) > 1),
                key=lambda i: popcount(d[i]), default=-1)
        if e == -1:
            raise CheckError("Independent verification found a coloring")
        if len(splits) >= 65536:
            raise CheckError("Independent refutation exceeded its certificate budget")
        splits.append(e)
        choices = d[e]
        while choices:
            poll()
            bit = choices & -choices
            choices ^= bit
            child = d.copy()
            child[e] = bit
            refute(child)

    refute([(1 << 15) - 1] * len(edges))
    return {
        "target_edges": target,
        "preorder_split_edges": splits,
        "replay": (
            "IDs are zero-based list indices. Start each edge with all 15 values. "
            "At each node prune values unsupported by any permitted star permutation "
            "at either endpoint to a fixed point. An empty domain closes the node. "
            "Otherwise consume one split edge and recurse for every remaining value "
            "of that edge in increasing order. All leaves must close and the stream "
            "must be consumed exactly."
        ),
    }


def connected(n):
    # First-discovery labels suffice for completeness up to isomorphism:
    # at u, place its remaining edges in nondecreasing neighbor order,
    # assigning consecutive fresh labels to previously undiscovered neighbors.
    left = [3] * n
    edges = []

    def extend(u, first, seen):
        poll()
        while u < n and left[u] == 0:
            poll()
            u += 1
            first = u + 1
        if u == n:
            yield tuple(edges)
            return
        if u >= seen:
            return
        for v in range(first, min(seen + 1, n)):
            poll()
            if left[v]:
                left[u] -= 1
                left[v] -= 1
                edges.append((u, v))
                yield from extend(u, v, max(seen, v + 1))
                edges.pop()
                left[v] += 1
                left[u] += 1

    yield from extend(0, 1, 1)


def cores(n):
    if n == 2:
        yield [(0, 1)] * 3, False
        return
    q = n // 2
    for k in range(1, q // 2 + 1):
        poll()
        edges = ([(i, (i + 1) % q) for i in range(q)] +
                 [(i, q + i) for i in range(q)] +
                 [(q + i, q + (i + k) % q) for i in range(q)])
        yield edges, (q == 5 and k == 2)

    t = n // 4
    if n == 4 * t and t >= 5 and t % 2:
        edges = []
        for i in range(t):
            poll()
            for j in (1, 2, 3):
                edges.append((4 * i, 4 * i + j))
                dest = 5 - j if i == t - 1 and j != 1 else j
                edges.append((4 * i + j, 4 * ((i + 1) % t) + dest))
        yield edges, False  # Flower snark.

    # A perfect matching is useful for sampling the reported class, not
    # a filter on the conjecture. Two-cycles and repeated edges are legal.
    rng = random.Random(n)
    for _ in range(8):
        poll()
        edges = []
        i = 0
        while i < n:
            poll()
            k = rng.randrange(2, min(9, n - i) + 1)
            if n - i - k == 1:
                k += 1
            edges.extend((i + j, i + (j + 1) % k) for j in range(k))
            i += k
        p = list(range(n))
        rng.shuffle(p)
        edges.extend(zip(p[::2], p[1::2]))
        yield edges, False


def decorate(core, n, sites):
    edges = list(core)
    for e in sites:
        poll()
        u, v = edges[e]
        edges[e] = (u, n)
        edges.extend([(n, v), (n, n + 1), (n + 1, n + 2), (n + 1, n + 3),
                      (n + 2, n + 3), (n + 2, n + 3)])
        n += 4
    return edges


def cases(n):
    if n == 0:
        yield ()
        return
    # A disconnected graph is colorable iff every component is colorable.
    if n <= 10:
        yield from connected(n)
        return
    yield from islice(connected(n), 4096 if n == 12 else 64)

    rng = random.Random(1000 + n)
    for buds in range(1 + min(3, (n - 2) // 4)):
        h = n - 4 * buds
        for core, petersen in cores(h):
            poll()
            m = len(core)
            if not buds:
                yield core
            elif petersen:
                for sites in combinations_with_replacement(range(m), buds):
                    poll()
                    if sites[0] % 5 == 0:  # Rotate its first edge to index 0 mod 5.
                        yield decorate(core, h, sites)
            else:
                for e in (0, m // 3, 2 * m // 3):
                    poll()
                    yield decorate(core, h, [e] * buds)
                for _ in range(6):
                    poll()
                    yield decorate(core, h, [rng.randrange(m) for _ in range(buds)])


def scheduled():
    # The citation supplies neither Wolf's edge list nor a checked order
    # bound. Do not invent either. If available, pass the example directly
    # as one JSON argument: {"n":vertex_count,"edges":[[u,v],...]}.
    if len(sys.argv) > 2:
        raise CheckError("Expected at most one JSON graph argument")
    if len(sys.argv) == 2:
        obj = json.loads(sys.argv[1])
        if not isinstance(obj, dict) or "n" not in obj or "edges" not in obj:
            raise CheckError("Expected a JSON object with n and edges")
        yield "argument", obj["n"], obj["edges"]
    for n in range(0, MAX_ORDER + 1, 2):
        poll()
        for edges in cases(n):
            poll()
            yield str(n), n, edges


def main():
    global deadline
    counts = {}
    witness = None
    status = "none_found"
    note = "No counterexample was found in the completed search."
    verifying = False
    try:
        for key, n, edges in scheduled():
            poll()
            if not colorable(n, edges):
                verifying = True
                deadline = START + 880
                certificate = direct_refutation(n, edges)
                witness = {"n": n, "edges": edges, "certificate": certificate}
                status = "counterexample"
                note = "Independent exhaustive edge-domain verification refutes this graph."
            counts[key] = counts.get(key, 0) + 1
            if witness is not None:
                break
    except TimeLimit:
        if verifying:
            status = "error"
            note = "Independent verification timed out without a certified witness."
        else:
            note = "The search deadline was reached without a verified counterexample."
    except (CheckError, ValueError, RecursionError) as exc:
        status = "error"
        note = str(exc).rstrip(".") + "."

    checked = (
        "Completed prefixes of this script's deterministic cases(n) streams, "
        "in order, counting duplicates; entries are order:prefix-length "
        "(argument denotes the optional supplied graph): " +
        (", ".join(k + ":" + str(v) for k, v in counts.items()) or "empty")
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
