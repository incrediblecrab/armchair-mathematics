```python
import time

DEADLINE = time.monotonic() + 870

import itertools
import json
import math
from fractions import Fraction


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


N_MAX = 16
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def indices(mask):
    while mask:
        tick()
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def white(n, a, b):
    # Both B and the question are symmetric, so compare sorted coordinates.
    # Strict reading: equality on the outer line is excluded; equality in
    # either coordinate is NOT strict domination by that point of B.
    if not (0 <= a <= b < n) or 2 * a + 3 * b >= 3 * n:
        return False

    # A discrete point dominates iff some integer k >= 5 satisfies
    # 2n/(n-b) < k and a*k < 3n. Only the smallest eligible k matters.
    k = max(5, 2 * n // (n - b) + 1)
    if a * k < 3 * n:
        return False

    # The sorted segment has 1/2 <= u <= 7/13 and 9u + 4v = 7.
    return not (13 * a < 7 * n and 8 * b < 5 * n and 9 * a + 4 * b < 7 * n)


def connected(g):
    seen = todo = 1
    while todo:
        tick()
        bit = todo & -todo
        new = g[bit.bit_length() - 1] & ~seen
        todo = (todo ^ bit) | new
        seen |= new
    return pop(seen) == len(g)


def minimal(g, d):
    degrees = tuple(map(pop, g))
    if min(degrees) != d or not connected(g):
        return False
    h = list(g)
    for i, di in enumerate(degrees):
        tick()
        if di <= d:
            continue
        for j in indices(g[i] & ((1 << i) - 1)):
            if degrees[j] <= d:
                continue
            h[i] ^= 1 << j
            h[j] ^= 1 << i
            if connected(h):
                return False
            h[i], h[j] = g[i], g[j]
    return True


def tail(cells, bit):
    first = cells[0] ^ bit
    return ((first,) if first else ()) + cells[1:]


def split(cells, neighbors):
    return tuple(s for c in cells for s in (c & neighbors, c & ~neighbors) if s)


def profile(cells, neighbors):
    return tuple(pop(c & neighbors) for c in cells)


def canonical(g, profiles):
    # Maximize the upper triangle in row-major order. After equal earlier
    # rows, the next vertex must come from the first remaining cell. Within
    # each cell its neighbors go first to maximize the current row.
    n = len(g)
    twins = []
    for i in range(n):
        tick()
        twins.append(sum(1 << j for j in range(n)
                         if not ((g[i] ^ g[j]) & ~((1 << i) | (1 << j)))))

    def larger(i, cells):
        tick()
        if i + 1 == n:
            return False
        choices = cells[0]
        while choices:
            tick()
            bit = choices & -choices
            u = bit.bit_length() - 1
            choices &= ~twins[u]  # Interchanging twins fixes the graph.
            rest = tail(cells, bit)
            p = profile(rest, g[u])
            if p > profiles[i]:
                return True
            if p == profiles[i] and larger(i + 1, split(rest, g[u])):
                return True
        return False

    return not larger(0, ((1 << n) - 1,))


def cores(n, d):
    # Generate complements with maximum degree D. In a canonical labeling,
    # row zero has D ones, and every row uses a prefix of each remaining
    # cell. The leaf test removes noncanonical choices of the row vertices.
    full = (1 << n) - 1
    D = n - 1 - d
    g = [0] * n
    profiles = [()] * n

    def visit(i, cells):
        tick()
        if i + 1 == n:
            actual = tuple(full ^ (1 << j) ^ g[j] for j in range(n))
            if minimal(actual, d) and canonical(g, profiles):
                yield actual
            return

        bit = 1 << i
        rest = tail(cells, bit)

        def rows(j, left, mask):
            tick()
            if j == len(rest):
                yield mask
                return
            c = rest[j]
            low = c & -c
            # Generator cells are contiguous and have identical earlier rows.
            top = min(left, pop(c)) if pop(g[low.bit_length() - 1]) < D else 0
            for count in range(top, -1, -1):
                tick()
                yield from rows(j + 1, left - count, mask | (low * ((1 << count) - 1)))

        options = (((1 << D) - 1) << 1,) if i == 0 else rows(0, D - pop(g[i]), 0)
        for mask in options:
            tick()
            profiles[i] = profile(rest, mask)
            g[i] ^= mask
            for j in indices(mask):
                g[j] ^= bit
            yield from visit(i + 1, split(rest, mask))
            for j in indices(mask):
                g[j] ^= bit
            g[i] ^= mask

    yield from visit(0, (full,))


def exact_path(start, target, labels, moves):
    # Space-bounded fallback, not a negative answer when a frontier fills.
    # Test for a walk of length <= 2**h by streaming all possible midpoints.
    def path(a, b, h):
        tick()
        if a == b:
            return True
        if not h:
            return any(q == b for q in moves(a))
        for middle in itertools.permutations(labels):
            tick()
            if path(a, middle, h - 1) and path(middle, b, h - 1):
                return True
        return False

    return path(start, target, (math.factorial(len(labels)) - 1).bit_length())


def fs_connected(x, y):
    n = len(x)
    identity = tuple(range(n))
    previous = [tuple(indices(x[i] & ((1 << i) - 1))) for i in identity]
    edges = [(j, i) for i in identity for j in previous[i]]
    down = [y[v] & ((1 << v) - 1) for v in identity]
    placement = [0] * n

    # Every state except a one-swap local minimum already has a path to a
    # smaller state. Generate just the minima, pruning inversions as we go.
    def minima(i, unused):
        tick()
        if not unused:
            yield tuple(placement)
            return
        choices = unused
        for j in previous[i]:
            choices &= ~down[placement[j]]
        for v in indices(choices):
            placement[i] = v
            yield from minima(i + 1, unused ^ (1 << v))

    def moves(p):
        a = list(p)
        for i, j in edges:
            tick()
            u, v = p[i], p[j]
            if y[u] & (1 << v):
                a[i], a[j] = v, u
                yield tuple(a)
                a[i], a[j] = u, v

    def can_descend(root):
        old, layer = set(), {root}
        cap = min(32768, 2 * n**4)
        while layer:
            tick()
            after = set()
            for p in layer:
                tick()
                for q in moves(p):
                    if q < root:
                        return True
                    if q not in old and q not in layer:
                        after.add(q)
                        if len(after) > cap:
                            return exact_path(root, identity, identity, moves)
            # In an undirected graph an edge changes BFS distance by at most 1.
            old, layer = layer, after
        return False

    for p in minima(0, (1 << n) - 1):
        tick()
        if p != identity and not can_descend(p):
            return False
    # Strict descent in a finite total order terminates at the identity.
    return True


def verify(n, xe, ye, claimed):
    # Start over from the one-based witness edge lists.
    vertices = tuple(range(1, n + 1))

    def rebuild(edges):
        adj = {v: set() for v in vertices}
        for u, v in edges:
            tick()
            if not (1 <= u < v <= n) or v in adj[u]:
                raise ValueError("invalid witness edge")
            adj[u].add(v)
            adj[v].add(u)
        reached, pending = {1}, [1]
        while pending:
            tick()
            for v in adj[pending.pop()]:
                tick()
                if v not in reached:
                    reached.add(v)
                    pending.append(v)
        if len(reached) != n:
            raise ValueError("disconnected input graph")
        return adj, min(map(len, adj.values()))

    X, a = rebuild(xe)
    Y, b = rebuild(ye)
    x, y = Fraction(a, n), Fraction(b, n)
    if (a, b) != claimed or 2 * min(x, y) + 3 * max(x, y) >= 3:
        raise ValueError("degree or outer boundary mismatch")
    if min(a, b) == 0:
        # For connected inputs this requires n=1, dominated by k=5.
        raise ValueError("zero-degree witness outside region")

    # Check both orientations explicitly. Beyond this bound 3/k is no
    # larger than either input coordinate.
    for k in range(5, 3 * n // min(a, b) + 1):
        tick()
        u, v = Fraction(3, k), 1 - Fraction(2, k)
        if (x < u and y < v) or (x < v and y < u):
            raise ValueError("dominated by discrete point")

    c = Fraction(7, 13)
    for u, v in ((Fraction(1, 2), Fraction(5, 8)),
                 (Fraction(5, 8), Fraction(1, 2))):
        tick()
        cuts = {Fraction(0), Fraction(1)}
        for w, end in ((x, u), (y, v)):
            t = (w - c) / (end - c)
            if 0 < t < 1:
                cuts.add(t)
        cuts = sorted(cuts)
        for t in cuts + [(l + r) / 2 for l, r in zip(cuts, cuts[1:])]:
            tick()
            if x < c + t * (u - c) and y < c + t * (v - c):
                raise ValueError("dominated by segment")

    # Independent move generator: choose adjacent labels in Y, locate
    # their preimages, and check adjacency in X. No descent pruning.
    def direct(p):
        pos = {v: i for i, v in enumerate(p, 1)}
        for u in vertices:
            tick()
            for v in Y[u]:
                tick()
                if u < v and pos[v] in X[pos[u]]:
                    q = list(p)
                    i, j = pos[u] - 1, pos[v] - 1
                    q[i], q[j] = q[j], q[i]
                    yield tuple(q)

    count = 0
    previous, current = set(), {vertices}
    while current:
        tick()
        count += len(current)
        following = set()
        for p in current:
            tick()
            for q in direct(p):
                if q not in previous and q not in current:
                    following.add(q)
                    if len(following) > min(65536, 4 * n**4):
                        count = 0
                        for target in itertools.permutations(vertices):
                            tick()
                            if exact_path(vertices, target, vertices, direct):
                                count += 1
                        return count
        previous, current = current, following
    return count


def search():
    done = 0
    degrees_done = []
    active = None
    tested = 0
    verifying = False

    def result(status, witness, note):
        parts = [f"all white pairs for 1 <= n <= {done}" if done else "no completed sizes"]
        if degrees_done:
            parts.append(f"n={done + 1}: all white pairs with sorted degrees in {degrees_done}")
        if active is not None:
            parts.append(f"n={done + 1}, sorted degrees {active}: first {tested} "
                         "edge-minimal isomorphism pairs in generator order")
        return dict(status=status, checked="; ".join(parts), witness=witness, note=note)

    def edge_list(g):
        return [(i + 1, j + 1) for j in range(len(g))
                for i in indices(g[j] & ((1 << j) - 1))]

    try:
        # No exhaustive white-region range was reported. Start with the
        # smallest sizes, then continue past 8 if time permits.
        for n in range(1, N_MAX + 1):
            tick()
            low = int(n > 1)
            for b in range(n - 1, low - 1, -1):
                tick()
                for a in range(b, low - 1, -1):
                    tick()
                    if not white(n, a, b):
                        continue
                    active, tested = (a, b), 0
                    # Inversion interchanges X and Y. At fixed actual degree,
                    # delete edges while preserving connectivity and the degree
                    # floor. The actual minimum cannot increase, so the cores
                    # stay in-domain. Adding edges only adds FS moves.
                    for y in cores(n, b):
                        tick()
                        for x in cores(n, a):
                            tick()
                            if a == b and x > y:
                                continue
                            if not fs_connected(x, y):
                                verifying = True
                                xe, ye = edge_list(x), edge_list(y)
                                reached = verify(n, xe, ye, (a, b))
                                if not 0 < reached < math.factorial(n):
                                    raise ValueError("independent reachability check disagrees")
                                tested += 1
                                witness = dict(n=n, X_edges=xe, Y_edges=ye,
                                               delta_X=a, delta_Y=b,
                                               reached_from_identity=reached)
                                return result("counterexample", witness,
                                              "Direct verification reached fewer than n! bijections.")
                            tested += 1
                    degrees_done.append(active)
                    active = None
            done = n
            degrees_done = []
        return result("none_found", None, "The specified size range was exhausted.")
    except Deadline:
        note = ("Time expired during independent verification of an uncounted pair."
                if verifying else "The wall-time budget expired; unfinished pairs are not counted.")
        return result("none_found", None, note)
    except Exception as exc:
        return result("error", None, f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
