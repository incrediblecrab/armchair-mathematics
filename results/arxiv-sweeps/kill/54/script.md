```python
import time

START = time.monotonic()
DEADLINE = START + 870  # Reserve time for independent witness verification.

import json
import math
import sys

sys.dont_write_bytecode = False if sys.dont_write_bytecode is False else True
sys.dont_write_bytecode = True

NMAX = 16


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


# Strict reading: equality passes, zero weights are allowed, and all
# nonnegative real weights must be covered, not just uniform weights.
# Bipartite graphs pass with Z empty. Components can be handled separately.
# If the shortest odd cycle has length g >= 5, the strongest admissible
# integer k is (g-3)//2; a pass at this k proves every weaker instance.


def neighbor_sets(chosen, available, forbidden):
    """Stream extensions of a neighbor set, never storing the subset family."""
    tick()
    yield chosen
    while available:
        tick()
        b = available & -available
        available ^= b
        yield from neighbor_sets(
            chosen | b, available & ~forbidden(b.bit_length() - 1), forbidden
        )


def constructions(n, g):
    # A shortest odd cycle is induced: a chord would give a shorter odd cycle.
    cycle = tuple(
        (1 << ((v - 1) % g)) | (1 << ((v + 1) % g)) for v in range(g)
    )

    def extend(adj, previous_parent, previous_mask):
        tick()
        m = len(adj)

        # If N(v) is contained in N(u), identifying v with u gives a
        # homomorphism onto G-v. Push weights forward and pull an OCT back.
        # The fold preserves odd girth: in either direction an odd cycle maps
        # to an odd closed walk, which contains an odd cycle no longer than it.
        # Thus a folded planar graph is covered by a smaller, earlier stratum.
        folds = 0
        for v, row in enumerate(adj):
            if any(u != v and (row & ~other) == 0
                   for u, other in enumerate(adj)):
                folds |= 1 << v

        if m == n:
            if not folds:
                yield adj
            return

        # Start a BFS queue with the whole cycle. Each new vertex's parent
        # is its least earlier neighbor. Parents are nondecreasing. Children
        # of one parent are pairwise nonadjacent (no triangles), so they may
        # be ordered by their masks of earlier neighbors. Rotate the cycle
        # to give the first extra vertex parent 0. Ties may give duplicates.
        top = 0 if m == g else m - 1
        if folds:
            # Beyond this parent the first folded vertex could never acquire
            # another neighbor, so no fold-free completion would be possible.
            top = min(top, (folds & -folds).bit_length() - 1)

        bad = [-1] * m

        def forbidden(v):
            if bad[v] == -1:
                reach = 1 << v
                for _ in range(g - 4):
                    nxt = 0
                    for j in indices(reach):
                        nxt |= adj[j]
                    reach = nxt
                bad[v] = reach
            return bad[v]

        # Two old neighbors of the new vertex would create a short odd
        # cycle iff joined by an odd walk of length <= g-4. Shorter such
        # walks can be padded to exactly g-4 by backtracking. Conversely,
        # closing a forbidden walk makes an odd closed walk shorter than g.
        for p in range(previous_parent, top + 1):
            tick()
            rest = ((1 << m) - (2 << p)) & ~forbidden(p)
            for s in neighbor_sets(1 << p, rest, forbidden):
                tick()
                if p == previous_parent and s < previous_mask:
                    continue
                if m + 1 == n:
                    if folds & ~s or any((s & ~row) == 0 for row in adj):
                        continue
                new = tuple(
                    row | ((1 << m) if s & (1 << i) else 0)
                    for i, row in enumerate(adj)
                ) + (s,)
                yield from extend(new, p, s)

    yield from extend(cycle, 0, 0)


def cycle_certificate(adj, g):
    # A homomorphism to C_d gives d deletion sets (the color classes).
    # Deleting any one leaves a graph mapping to a path; the lightest
    # class therefore proves the bound for arbitrary real weights.
    d = g - 2
    permitted = [
        (1 << ((i - 1) % d)) | (1 << ((i + 1) % d)) for i in range(d)
    ]
    color = [0] * len(adj)

    def complete(v):
        tick()
        if v == len(adj):
            return True
        options = (1 << d) - 1
        for u in indices(adj[v] & ((1 << v) - 1)):
            options &= permitted[color[u]]
        for c in indices(options):
            color[v] = c
            if complete(v + 1):
                return True
        return False

    for backwards in range(g):
        tick()
        # Around the root cycle take g-1 forward steps and one backward
        # step: the net displacement is d, so the closing edge also works.
        for v in range(1, g):
            step = -1 if v - 1 == backwards else 1
            color[v] = (color[v - 1] + step) % d
        if complete(g):
            return True
    return False


def obstruction(adj, live):
    """Return zero if bipartite, else a vertex mask containing an odd cycle."""
    color = [-1] * len(adj)
    path = [0] * len(adj)
    for root in indices(live):
        if color[root] != -1:
            continue
        color[root] = 0
        path[root] = 1 << root
        queue = [root]
        for u in queue:
            tick()
            for v in indices(adj[u] & live):
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    path[v] = path[u] | (1 << v)
                    queue.append(v)
                elif color[v] == color[u]:
                    return path[u] | path[v]
    return 0


def weight_test(adj, d):
    # Fractional packing LP, with one column per OCT:
    #   max sum x_Z,  sum_{Z containing v} x_Z <= 1,  x_Z >= 0.
    # A feasible value >= d certifies every real weight assignment:
    # sum_Z x_Z*w(Z) <= sum_v w_v. Conversely a dual y >= 0 with
    # y(Z) >= 1 for every OCT and sum y < d is a refuting assignment.
    n = len(adj)
    full = (1 << n) - 1
    cache = {}

    def price(y, room, live, allowed):
        """Find any OCT of cost strictly below the original budget."""
        tick()
        if live not in cache:
            if len(cache) >= 512:
                cache.clear()
            cache[live] = obstruction(adj, live)
        hit = cache[live]
        if not hit:
            return full ^ live
        # Every completion must hit this obstruction. Partition completions
        # by their first chosen vertex in it. All costs here are nonnegative.
        options = hit & allowed
        while options:
            tick()
            b = options & -options
            options ^= b
            allowed ^= b
            cost = y[b.bit_length() - 1]
            if cost < room:
                z = price(y, room - cost, live ^ b, allowed)
                if z is not None:
                    return z
        return None

    # Start with the slack basis. Rows store det(B)*B^-1*[1 | I],
    # so even the simplex pivots use only integers.
    det = 1
    rows = [[1] + [int(i == j) for j in range(n)] for i in range(n)]
    basic_cost = [0] * n
    while True:
        tick()
        dual = [
            sum(row[j] for row, c in zip(rows, basic_cost) if c)
            for j in range(n + 1)
        ]
        if dual[0] >= d * det:
            return None
        y = dual[1:]
        neg = next((i for i in range(n) if y[i] < 0), None)
        if neg is not None:
            column, cost = 1 << neg, 0  # An improving slack.
        else:
            column, cost = price(y, det, full, full), 1
            if column is None:
                # All OCT costs are >= det, while sum(y) < d*det.
                common = 0
                for value in y:
                    common = math.gcd(common, value)
                if not common:
                    raise ArithmeticError("zero dual cannot price all OCTs")
                return [value // common for value in y]

        js = tuple(indices(column))
        h = [sum(row[j + 1] for j in js) for row in rows]
        r = None
        for i in range(n):
            if h[i] <= 0:
                continue
            # Lexicographic ratio test for RHS 1 + (eps, eps^2, ...).
            # This prevents cycling without storing previously seen bases.
            if r is None or (
                tuple(x * h[r] for x in rows[i])
                < tuple(x * h[i] for x in rows[r])
            ):
                r = i
        if r is None:
            raise ArithmeticError("unbounded direction in bounded OCT packing")

        pivot = rows[r]
        p = h[r]
        for i in range(n):
            if i != r:
                # Replacing basis column r gives determinant p. The new
                # scaled inverse is integral by the adjugate identity.
                rows[i] = [
                    (p * x - h[i] * a) // det for x, a in zip(rows[i], pivot)
                ]
        det = p
        basic_cost[r] = cost


def edges_of(adj):
    return [[u, v] for u, row in enumerate(adj)
            for v in indices(row & ((1 << u) - 1))]


def candidate(nx, adj, g):
    d = g - 2
    # This positive certificate is valid even without planarity. Failure
    # to obtain it says nothing: filter planarity and then use the exact LP.
    if cycle_certificate(adj, g):
        return None
    edges = edges_of(adj)
    graph = nx.Graph()
    graph.add_nodes_from(range(len(adj)))
    graph.add_edges_from(edges)
    if not nx.check_planarity(graph)[0]:
        return None
    weights = weight_test(adj, d)
    if weights is None:
        return None
    return {"n": len(adj), "k": (g - 3) // 2, "edges": edges, "weights": weights}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(nx, obj):
    # Rebuild solely from the proposed witness; use neither the construction
    # invariant nor the search's obstruction, pricing, or simplex routines.
    n, k, edges, w = (obj[s] for s in ("n", "k", "edges", "weights"))
    require(type(k) is int and k >= 1 and type(n) is int and 1 <= n <= NMAX,
            "invalid order or parameter")
    require(len(w) == n and all(type(x) is int and x >= 0 for x in w)
            and sum(w) > 0, "invalid witness weights")
    nbr = [set() for _ in range(n)]
    for u, v in edges:
        require(type(u) is int and type(v) is int and 0 <= u < n and
                0 <= v < n and u != v and v not in nbr[u], "not a simple graph")
        nbr[u].add(v)
        nbr[v].add(u)

    # A short odd cycle exists iff a short odd closed walk exists.
    for source in range(n):
        reach = {source}
        for length in range(1, 2 * k + 3):
            tick()
            reach = {v for u in reach for v in nbr[u]}
            require(length % 2 == 0 or source not in reach, "odd girth too small")

    # Obtain an integer straight-line drawing, then check it geometrically.
    # The planarity routine's Boolean answer is not the verification.
    from networkx.algorithms.planar_drawing import combinatorial_embedding_to_pos

    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    tick()
    planar, embedding = nx.check_planarity(graph)
    require(planar, "no planar embedding")
    pos = combinatorial_embedding_to_pos(embedding)
    points = [tuple(pos[v]) for v in range(n)]
    require(all(len(p) == 2 and all(type(x) is int for x in p) for p in points)
            and len(set(points)) == n, "invalid integer drawing")

    def turn(u, v, s):
        x, y = points[u]
        a, b = points[v]
        c, e = points[s]
        return (a - x) * (e - y) - (b - y) * (c - x)

    for i, (u, v) in enumerate(edges):
        tick()
        for s in range(n):
            if s != u and s != v and turn(u, v, s) == 0:
                require(any((points[s][j] - points[u][j]) *
                            (points[s][j] - points[v][j]) > 0 for j in (0, 1)),
                        "drawing has a vertex on an edge")
        for a, b in edges[:i]:
            require(not (turn(u, v, a) * turn(u, v, b) < 0 and
                         turn(a, b, u) * turn(a, b, v) < 0),
                    "drawing has crossing edges")

    def bipartite_after(z):
        # Each surviving edge equates each endpoint's color with the
        # other's opposite. The equations are consistent exactly when
        # no vertex is equated with its own opposite.
        parent = list(range(2 * n))

        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        for u, v in edges:
            if not z & ((1 << u) | (1 << v)):
                parent[root(u)] = root(v + n)
                parent[root(v)] = root(u + n)
        return all(root(i) != root(i + n) for i in range(n))

    total = sum(w)
    for z in range(1 << n):
        tick()
        deleted = sum(w[i] for i in range(n) if z & (1 << i))
        if (2 * k + 1) * deleted <= total:
            require(not bipartite_after(z), "a budget-feasible transversal exists")
    obj["drawing"] = points


def main():
    global DEADLINE
    last = active = witness = None
    count = 0
    verifying = False
    status = "none_found"
    note = "The finite search range was exhausted without a counterexample."
    try:
        import networkx as nx

        # Extra vertices beyond the forced cycle drive the branching cost.
        # Within each such stratum try smaller orders first.
        for excess in range(NMAX - 4):
            for g in range(5, NMAX - excess + 1, 2):
                tick()
                n = g + excess
                active, count = (n, g), 0
                for adj in constructions(n, g):
                    tick()
                    obj = candidate(nx, adj, g)
                    if obj is not None:
                        verifying = True
                        DEADLINE = START + 891
                        verify(nx, obj)
                        witness = obj
                        status = "counterexample"
                        note = "The drawing and every budget-feasible deletion were independently checked."
                    count += 1
                    if witness is not None:
                        break
                if witness is not None:
                    break
                last, active = active, None
            if witness is not None:
                break
    except TimeUp:
        if verifying:
            status = "error"
            note = "Independent verification timed out before the candidate could be certified."
        else:
            note = "The wall-time cutoff was reached without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    checked = (
        "Connected simple planar graphs, n=order and g=shortest odd cycle, "
        "5<=g<=n<=16, g odd; testing k=(g-3)//2, whose pass covers all "
        "admissible k. Bipartite inputs pass with empty deletion. "
        "Complete (n,g) strata in increasing (n-g,g) order: "
        + ("none" if last is None else f"through {last} inclusive")
    )
    if active is not None:
        checked += (f"; in {active}, first {count} completed fold-free BFS "
                    "construction leaves in script order, counting repeated "
                    "encodings and including pre-planarity passes or rejections")
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
