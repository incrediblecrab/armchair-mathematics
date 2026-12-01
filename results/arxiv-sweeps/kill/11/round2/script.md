```python
import time

START = time.monotonic()
DEADLINE = START + 835

import itertools
import json
from functools import lru_cache


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def graph(n, edges):
    g = [0] * n
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v or g[u] & (1 << v):
            raise ValueError("Invalid edge in simple graph construction")
        g[u] |= 1 << v
        g[v] |= 1 << u
    return tuple(g)


def edges(g):
    return [(u, v) for u, row in enumerate(g) for v in bits(row) if u < v]


# A tile has three left and three right sockets. Equal left/right socket
# vertices are allowed, but each side separately is injective.
TILES = (
    (graph(4, [(0, 3), (1, 3), (2, 3)]), (0, 1, 2), (0, 1, 2)),
    (graph(4, [(0, 1), (0, 2), (1, 3)]), (0, 2, 3), (1, 2, 3)),
)
NAMES = ("flower-claw", "Petersen-two-column")


def pairing(es, boundary):
    """Compress path components; reject even one component without endpoints."""
    parent = {}

    def root(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            x = parent[x]
        return x

    for u, v in es:
        a, b = root(u), root(v)
        parent[a] = b
    groups = {root(x): [] for x in parent}
    for x in boundary:
        groups[root(x)].append(x)
    if any(len(s) != 2 for s in groups.values()):
        return None
    return tuple(sorted(tuple(sorted(s)) for s in groups.values()))


def tile_profile(tile, deleted):
    g, left, right = tile
    inner = [(u + 6, v + 6) for u, v in edges(g) if deleted not in (u, v)]
    sockets = [(i, u + 6) for i, u in enumerate(left + right) if u != deleted]
    choices = inner + sockets
    profile = set()
    for mask in range(1 << len(choices)):
        tick()
        used = [choices[i] for i in bits(mask)]
        deg = [0] * 10
        for u, v in used:
            deg[u] += 1
            deg[v] += 1
        if any(deg[6 + u] != 2 for u in range(4) if u != deleted):
            continue
        p = pairing(used, [i for i in range(6) if deg[i]])
        if p is not None:
            profile.add(p)
    return tuple(sorted(profile))


@lru_cache(maxsize=8192)
def stitch(p, q):
    a = {x for e in p for x in e}
    b = {x + 3 for e in q for x in e}
    if (a & {3, 4, 5}) != (b & {3, 4, 5}):
        return None
    es = p + tuple((u + 3, v + 3) for u, v in q)
    out = pairing(es, (a | b) - {3, 4, 5})
    if out is None:
        return None
    return tuple(sorted((u if u < 3 else u - 3, v if v < 3 else v - 3)
                        for u, v in out))


@lru_cache(maxsize=8192)
def product(P, Q):
    out = set()
    for p in P:
        tick()
        for q in Q:
            r = stitch(p, q)
            if r is not None:
                out.add(r)
    return tuple(sorted(out))


def lengths(tile):
    # P_k describes the intact strip. D_k is the SET of profiles obtained by
    # individual deletions, not their union: every member must pass its test.
    A = tile_profile(tile, -1)
    D1 = tuple(sorted({tile_profile(tile, v) for v in range(4)}))
    P, D = A, D1
    history, rows, seen = [], [], {}
    for k in range(1, 97):
        tick()
        history.append(P)
        if k >= 4:
            state = (history[-3], history[-2], P, D)
            if state in seen:
                j = seen[state]
                return rows, (f"all k>=4; representatives 4..{k-1}, "
                              f"exact period {k-j} from {j}")
            seen[state] = k
            rows.append((k, P, D, history[-3]))
        D = tuple(sorted({product(d, A) for d in D} |
                         {product(P, d) for d in D1}))
        P = product(P, A)
    return rows, "k=4..96 inclusive"


def build(core, left, right, tile, k, open_middle=False):
    """Close a k-tile strip with the core, or leave two end tiles as a collar."""
    g, L, R = tile
    n = len(core)
    es = edges(core)
    for i in range(k):
        tick()
        base = n + 4 * i
        es.extend((base + u, base + v) for u, v in edges(g))
        if i and not open_middle:
            es.extend((base - 4 + u, base + v) for u, v in zip(R, L))
    last = n + 4 * (k - 1)
    es.extend((u, n + v) for u, v in zip(left, L))
    es.extend((u, last + v) for u, v in zip(right, R))
    return graph(n + 4 * k, es)


def square_list(g, degree):
    # Canonical cyclic orders, without requiring the square to be induced.
    for a in range(len(g)):
        tick()
        for b, d in itertools.combinations((v for v in bits(g[a]) if v > a), 2):
            for c in bits(g[b] & g[d]):
                if c > a and 3 in (degree[a], degree[b], degree[c], degree[d]):
                    yield a, b, c, d


@lru_cache(maxsize=65536)
def local_route(core, gone, ends, links):
    # Each link is an entire nonempty strip path. One new degree-two vertex
    # forces its use. Distinct paths between the same sockets stay distinct.
    g = list(core)
    for u, v in links:
        if u == v or gone & ((1 << u) | (1 << v)):
            # A return to one core vertex can only make an isolated cycle;
            # there are always at least two surviving core vertices.
            return False
        b = 1 << len(g)
        g[u] |= b
        g[v] |= b
        g.append((1 << u) | (1 << v))
    live = ((1 << len(g)) - 1) ^ gone
    g = [r & live for r in g]
    if any(g[v].bit_count() < (1 if v in ends else 2) for v in bits(live)):
        return False

    start = ends[0] if ends else min(bits(live), key=lambda v: g[v].bit_count())
    failed = set()

    def extend(v, rest):
        tick()
        if not rest:
            return v == ends[1] if ends else bool(g[v] & (1 << start))
        if ends and v == ends[1]:
            return False
        key = (v, rest)
        if key in failed:
            return False
        choices = g[v] & rest
        if ends and rest != 1 << ends[1]:
            choices &= ~(1 << ends[1])
        for w in bits(choices):
            if extend(w, rest ^ (1 << w)):
                return True
        if len(failed) < 16000:
            failed.add(key)
        return False

    return extend(start, live ^ (1 << start))


def tester(core, sockets):
    mapped = {}

    def possible(profile, gone=0, ends=()):
        for p in profile:
            tick()
            if p not in mapped:
                mapped[p] = tuple(sorted(tuple(sorted((sockets[u], sockets[v])))
                                         for u, v in p))
            if local_route(core, gone, ends, mapped[p]):
                return True
        return False

    return possible


def planted_frames(kind):
    # Perturb consecutive columns of a flower or generalized Petersen graph
    # so a three-edge path can become a square. Try edge additions as well as
    # degree-preserving switches; a twist is applied later at the right seam.
    for size in ((2, 3) if kind == 0 else (3, 5, 7)):
        if kind == 0:
            n = 4 * size
            es = [(4*i + j, 4*i + 3) for i in range(size) for j in range(3)]
            es += [(4*i + j, 4*i + 4 + j) for i in range(size-1) for j in range(3)]
            L, R = (0, 1, 2), tuple(n-4+j for j in range(3))
        else:
            n = 2 * size
            es = [(i, size+i) for i in range(size)]
            es += [(i, i+1) for i in range(size-1)]
            es += [(size+i, size+i+2) for i in range(size-2)]
            L, R = (0, size, size+1), (size-1, n-2, n-1)
        g = graph(n, es)
        base = frozenset(edges(g))
        seen = {base}
        yield g, L, R
        for u, v in itertools.combinations(range(n), 2):
            tick()
            if g[u] & (1 << v):
                continue
            if not any(g[x] & g[v] for x in bits(g[u])):
                continue
            add = base | {(u, v)}
            variants = [add]
            for x, y in itertools.product(bits(g[u]), bits(g[v])):
                if x != y and not g[x] & (1 << y):
                    variants.append((add - {tuple(sorted((u, x))),
                                            tuple(sorted((v, y)))}) |
                                    {tuple(sorted((x, y)))})
            for f in variants:
                if f not in seen:
                    seen.add(f)
                    yield graph(n, f), L, R


def motifs():
    square = {(0, 1), (1, 2), (2, 3), (0, 3)}
    k23 = square | {(0, 4), (2, 4)}
    yield graph(5, k23)
    for n in (4, 5, 6):
        extra = sorted(set(itertools.combinations(range(n), 2)) - square)
        for count in range(len(extra) + 1):
            for s in itertools.combinations(extra, count):
                tick()
                es = square.union(s)
                if n == 5 and es == k23:
                    continue
                g = graph(n, es)
                if all(g):
                    yield g


def templates():
    for kind in range(2):
        for core, L, R in planted_frames(kind):
            tick()
            for twist in itertools.permutations(R):
                yield kind, core, L, twist
    # Include K2,3 with a singly attached terminal: deleting its two
    # neighbours inside the block can leave a leaf at the wrong endpoint.
    for core in motifs():
        n = len(core)
        for L in itertools.permutations(range(n), 3):
            tick()
            for R in itertools.permutations(range(n), 3):
                tick()
                if L == tuple(sorted(L)):  # simultaneous claw-rail symmetry
                    yield 0, core, L, R
                yield 1, core, L, R


def inspect(kind, core, L, R, rows):
    sockets = L + R
    degree = [row.bit_count() + sockets.count(v) for v, row in enumerate(core)]
    if min(degree) < 3:
        return
    # A cubic vertex on a triangle rules out hypohamiltonicity: deleting
    # one triangle neighbour forces the opposite edge, allowing reinsertion.
    for u, v in edges(core):
        if degree[u] == 3 and core[u] & core[v]:
            return
        if degree[v] == 3 and core[u] & core[v]:
            return

    tile = TILES[kind]
    _, tl, tr = tile
    core_squares = list(square_list(core, degree))

    # A square meeting the strip must use two edges at the same seam (k>=4).
    # Seam edges form a matching, so these edges require adjacent vertices
    # on BOTH sides. No square is wholly inside the strip: tiles are trees,
    # and no pair of rails is adjacent at both ends of an inter-tile seam.
    crosses = any(
        core[side[i]] & (1 << side[j]) and tile[0][ports[i]] & (1 << ports[j])
        for side, ports in ((L, tl), (R, tr))
        for i, j in itertools.combinations(range(3), 2)
    )
    if not core_squares and not crosses:
        return

    test = tester(core, sockets)
    cap_test, cap_squares = None, []
    for k, whole, punctures, middle in rows:
        tick()
        if test(whole) or not all(test(p) for p in punctures):
            continue
        if not all(test(whole, 1 << v) for v in range(len(core))):
            continue

        if crosses and cap_test is None:
            n = len(core)
            cap = build(core, L, R, tile, 2, open_middle=True)
            pins = tuple(n + v for v in tr) + tuple(n + 4 + v for v in tl)
            cd = [r.bit_count() + pins.count(v) for v, r in enumerate(cap)]
            cap_squares = [s for s in square_list(cap, cd) if max(s) >= n]
            cap_test = tester(cap, pins)

        for squares, query, profile, collar in (
                (core_squares, test, whole, False),
                (cap_squares, cap_test, middle, True)):
            for a, b, c, d in squares:
                tick()
                ac = query(profile, (1 << b) | (1 << d), (a, c))
                bd = query(profile, (1 << a) | (1 << c), (b, d))
                if not (ac and bd):
                    sq = [a, b, c, d]
                    if collar:
                        sq = [v + 4*(k-2) if v >= len(core)+4 else v for v in sq]
                    return k, sq, (ac, bd)


def direct(g, deleted, endpoints=()):
    """Independent full-graph solver: choose edges, not paths or tile states."""
    live = set(range(len(g))) - set(deleted)
    target = {v: 1 if v in endpoints else 2 for v in live}
    inc = {v: 0 for v in live}
    adj = {v: [] for v in live}
    m = 0
    for u, v in edges(g):
        tick()
        if u in live and v in live:
            bit = 1 << m
            m += 1
            inc[u] |= bit
            inc[v] |= bit
            adj[u].append((v, bit))
            adj[v].append((u, bit))

    def search(on, free):
        while True:
            tick()
            before = free
            branch = None
            for v in live:
                opts = inc[v] & free
                r = target[v] - (inc[v] & on).bit_count()
                h = opts.bit_count()
                if not 0 <= r <= h:
                    return False
                if r == 0 or r == h:
                    if r:
                        on |= opts
                    free &= ~opts
                elif branch is None or h < branch[0]:
                    branch = (h, opts, r)
            if before == free:
                break

        allowed = on | free
        stack = [min(live)]
        reached = set(stack)
        while stack:
            tick()
            for w, bit in adj[stack.pop()]:
                if allowed & bit and w not in reached:
                    reached.add(w)
                    stack.append(w)
        if len(reached) != len(live):
            return False
        if not free:
            # A connected simple graph with these degrees is precisely the
            # required spanning cycle, or the path with the specified ends.
            return True
        _, opts, r = branch
        for choice in itertools.combinations(bits(opts), r):
            tick()
            if search(on | sum(1 << i for i in choice), free ^ opts):
                return True
        return False

    return search(0, (1 << m) - 1)


def verify(kind, core, L, R, k, sq, predicted):
    g = build(core, L, R, TILES[kind], k)
    n = len(g)
    a, b, c, d = sq
    if len(set(sq)) != 4 or not all(0 <= v < n for v in sq):
        raise ValueError("Invalid witness square vertices")
    if not all(g[u] & (1 << v) for u, v in zip(sq, sq[1:] + sq[:1])):
        raise ValueError("Missing witness square edge")
    if not any(g[v].bit_count() == 3 for v in sq):
        raise ValueError("Witness square lacks a cubic vertex")
    if direct(g, ()) or not all(direct(g, (v,)) for v in range(n)):
        raise ValueError("Independent hypohamiltonicity check disagreed")
    actual = (direct(g, (b, d), (a, c)), direct(g, (a, c), (b, d)))
    if actual != predicted or all(actual):
        raise ValueError("Independent endpoint-path check disagreed")
    return {"n": n, "vertices": f"0..{n-1}", "edges": edges(g),
            "square_abcd": sq, "has_ac_after_bd": actual[0],
            "has_bd_after_ac": actual[1], "strip": NAMES[kind], "k": k}


def main():
    global DEADLINE
    done = 0
    ranges = []
    verifying = False
    witness = None
    try:
        tables = []
        for name, tile in zip(NAMES, TILES):
            rows, description = lengths(tile)
            tables.append(rows)
            ranges.append(name + ": " + description)
        for kind, core, L, R in templates():
            tick()
            hit = inspect(kind, core, L, R, tables[kind])
            if hit is not None:
                verifying = True
                DEADLINE = START + 880
                witness = verify(kind, core, L, R, *hit)
                break
            done += 1
        if witness is None:
            status, note = "none_found", "The constructed families searched do not refute the conjecture."
        else:
            status, note = "counterexample", "Independent full-graph edge enumeration confirmed the refutation."
    except Deadline:
        if verifying:
            status, note = "error", "Independent verification did not finish before its deadline."
        else:
            status, note = "none_found", "The search deadline was reached without a verified refutation."
    except Exception as exc:
        status, note = "error", f"Search failed with {type(exc).__name__}: {exc}."
    checked = (f"First {done} complete (strip,core,left,right) templates in templates() "
               "yield order, every qualifying square or exact domain exclusion; "
               + "; ".join(ranges))
    if witness is not None:
        checked += "; additionally the displayed witness in the next template"
    else:
        checked += "; no unfinished template counted"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
