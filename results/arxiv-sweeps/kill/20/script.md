```python
import time

START = time.monotonic()

import json
from functools import lru_cache
from itertools import combinations

deadline = START + 745  # Reserve time for independent verification.
ticks = 0


class TimeUp(Exception):
    pass


def check_time():
    if time.monotonic() >= deadline:
        raise TimeUp


def tick():
    global ticks
    ticks += 1
    if not (ticks & 255):
        check_time()


# A rooted tree is an opening color, its sorted child encodings, and a zero.
FREE, BLANK, IN, OUT = 1, 2, 3, 4
OPEN = tuple(bytes([i]) for i in range(5))
REVERSE = (0, FREE, BLANK, OUT, IN)


def node(color, children):
    return OPEN[color] + b"".join(sorted(children)) + b"\0"


@lru_cache(65536)
def kids(t):
    result = []
    start = 1
    depth = 0
    for i in range(1, len(t) - 1):
        depth += 1 if t[i] else -1
        if depth == 0:
            result.append(t[start:i + 1])
            start = i + 1
    return tuple(result)


@lru_cache(65536)
def reverse(t):
    return node(REVERSE[t[0]], map(reverse, kids(t)))


def selections(pool, total, start=0):
    """Distinct branches of exactly the requested total vertex count."""
    tick()
    if total == 0:
        yield ()
        return
    for i in range(start, len(pool)):
        size, t = pool[i]
        if size > total:
            break
        if size == total:
            yield (t,)
        elif 2 * size <= total:
            for tail in selections(pool, total - size, i + 1):
                yield (t,) + tail


@lru_cache(32768)
def cost_parts(t):
    # Count connected vertex subsets weighted by 2^(number of boundary edges).
    # The first term contains the root; the second excludes it.
    anchored, below = 1, 0
    for child in kids(t):
        a, b = cost_parts(child)
        anchored *= 2 + a
        below += 2 * a + b
    return anchored, below


def case_key(t):
    tick()
    return sum(cost_parts(t)), t


def cases(n):
    h = n // 2
    pool = []
    majors = []
    twig = node(FREE, ())
    for size in range(1, h + 1):
        previous = majors
        majors = [node(BLANK, cs) for cs in selections(pool, size - 1)
                  if len(cs) >= 2]
        # At a major vertex, an internal stem reaches the next major in
        # one or two edges; a leaf stem reaches its leaf in one to three.
        stems = majors + [node(BLANK, (t,)) for t in previous]
        if size <= 3:
            stems.append(twig)
            twig = node(BLANK, (twig,))
        pool.extend((size, t) for t in sorted(stems))

    roots = []
    for cs in selections(pool, n - 1):
        if len(cs) < 3:
            continue
        # The pool size bound makes the root a centroid. Away from it the
        # parent-side branch is larger than every child branch, so checking
        # for twins among children suffices at every vertex.
        big = cs[-1]
        if n % 2 == 0 and len(big) == 2 * h and len(kids(big)) >= 2:
            if node(BLANK, cs[:-1]) > big:
                continue  # Two major centroids: keep one rooting.
        roots.append(node(BLANK, cs))

    # At these sizes a degree-two centroid cannot lie on a leaf thread.
    # A unique such centroid lies between two adjacent majors. In the
    # bicentroid case at least one centroid is major and was used above.
    if n % 2:
        for a, b in combinations(majors, 2):
            roots.append(node(BLANK, (a, b)))
    roots.sort(key=case_key)
    return roots


# Fast solver. An active vertex is blank, has seen only incoming arrows,
# or has seen only outgoing arrows. A permanently safe vertex can be split
# into independent free endpoints, one for each remaining branch.
@lru_cache(65536)
def nim(t):
    if len(t) == 2:
        return 0
    size = len(t)
    while True:
        cs = kids(t)
        for i, b in enumerate(cs):
            if 2 * len(b) >= size:
                up = node(t[0], cs[:i] + cs[i + 1:])
                other = node(b[0], kids(b) + (up,))
                if 2 * len(b) == size:
                    return grundy(min(t, other, reverse(t), reverse(other)))
                t = other
                break
        else:
            return grundy(min(t, reverse(t)))


@lru_cache(131072)
def outcomes(side):
    """Side nimbers if the cut edge points in/out at its root; -1 is illegal."""
    cs = kids(side)
    color = side[0]
    if color == BLANK:
        if not cs:
            return -1, -1
        return nim(node(IN, cs)), nim(node(OUT, cs))

    safe = 0
    for c in cs:
        safe ^= nim(node(FREE, (c,)))
    if color == FREE:
        return safe, safe
    same = nim(side) if cs else -1
    return (same, safe) if color == IN else (safe, same)


@lru_cache(131072)
def grundy(t):
    tick()
    seen = 0
    stack = [(t, b"")]
    while stack:
        down, up = stack.pop()
        cs = kids(down)
        for i, child in enumerate(cs):
            if i and child == cs[i - 1]:
                continue
            rest = cs[:i] + cs[i + 1:]
            parent_side = node(down[0], rest + ((up,) if up else ()))
            a, b = outcomes(parent_side)
            c, d = outcomes(child)
            if a >= 0 and d >= 0:
                seen |= 1 << (a ^ d)
            if b >= 0 and c >= 0:
                seen |= 1 << (b ^ c)
            if len(child) > 2:
                stack.append((child, parent_side))
    return ((seen + 1) & ~seen).bit_length() - 1


def lift(t, extra):
    edges = []
    count = 0

    def visit(s, parent):
        nonlocal count
        v = count
        count += 1
        if parent is not None:
            edges.append((parent, v))
        for child in kids(s):
            visit(child, v)

    visit(t, None)
    degree = [0] * count
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    leaves = [v for v, d in enumerate(degree) if d == 1]
    for v in leaves:
        edges.append((v, count))
        count += 1
    if extra:
        edges.extend([(leaves[0], count), (count, count + 1)])
    return edges


def inspect_tree(edges):
    """Recover m and all thread lengths from the original, unsplit tree."""
    n = 1 + max(max(e) for e in edges)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    visited = {0}
    stack = [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in visited:
                visited.add(v)
                stack.append(v)
    if len(visited) != n or len(edges) != n - 1:
        raise ValueError("witness is not a tree")

    guarded = {v for v in range(n) if any(len(adj[w]) == 1 for w in adj[v])}
    pieces = {}
    m = 0
    for i, (u, v) in enumerate(edges):
        if len(adj[u]) == 1 or len(adj[v]) == 1:
            continue
        m += 1
        a = (u, i if u in guarded else -1)
        b = (v, i if v in guarded else -1)
        pieces.setdefault(a, []).append(b)
        pieces.setdefault(b, []).append(a)

    lengths = {"internal": [], "leaf": []}
    for a, neighbors in pieces.items():
        if len(neighbors) == 2:
            continue
        for b in neighbors:
            prev, cur, length = a, b, 1
            while len(pieces[cur]) == 2:
                x, y = pieces[cur]
                prev, cur = cur, y if x == prev else x
                length += 1
            if a < cur:
                kind = "internal" if len(neighbors) >= 3 and len(pieces[cur]) >= 3 else "leaf"
                lengths[kind].append(length)
    for values in lengths.values():
        values.sort()
    if sum(map(sum, lengths.values())) != m:
        raise ValueError("thread decomposition did not cover the non-pendant edges")
    if any(x > 2 for x in lengths["internal"]) or any(x > 3 for x in lengths["leaf"]):
        raise ValueError("witness violates a thread bound")
    return m, lengths


def direct_value(edges):
    """Independent labeled-edge solver, starting with every original edge."""
    n = 1 + max(max(e) for e in edges)
    adj = [[] for _ in range(n)]
    incident = [0] * n
    head = [0] * n
    for i, (u, v) in enumerate(edges):
        bit = 1 << i
        incident[u] |= bit
        incident[v] |= bit
        head[v] |= bit  # Forward orientation is u -> v.
        adj[u].append((v, i))
        adj[v].append((u, i))

    left = []
    for i, (u, _) in enumerate(edges):
        mask = 0
        stack = [(u, i)]
        while stack:
            v, parent_edge = stack.pop()
            for w, j in adj[v]:
                if j != parent_edge:
                    mask |= 1 << j
                    stack.append((w, j))
        left.append(mask)

    def indices(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask ^= bit

    @lru_cache(8192)
    def plan(s):
        fringe = 0
        for i in indices(s):
            u, v = edges[i]
            fringe |= incident[u] | incident[v]
        fringe &= ~s
        moves = []
        for i in indices(s):
            bit = 1 << i
            guards = []
            for v in edges[i]:
                star = incident[v]
                if not (star & ~(fringe | bit)):
                    guards.append((star, head[v], star ^ head[v]))
            a = s & left[i]
            moves.append((bit, a, s ^ (a | bit), guards))
        return fringe, moves

    def value(s, forward):
        if not s:
            return 0
        fringe, _ = plan(s)
        forward &= fringe
        return evaluate(s, min(forward, fringe ^ forward))

    @lru_cache(262144)
    def evaluate(s, forward):
        tick()
        options = set()
        for bit, a, b, guards in plan(s)[1]:
            for oriented in (forward, forward | bit):
                # On a fully oriented star these two bit patterns are exactly
                # all-in and all-out. This also rejects every pendant move.
                if any((oriented & star) in (all_in, all_out)
                       for star, all_in, all_out in guards):
                    continue
                # Removing the played edge separates its two sides. All
                # original edges on the fringe of either side are now marked.
                options.add(value(a, oriented) ^ value(b, oriented))
        g = 0
        while g in options:
            g += 1
        return g

    return value((1 << len(edges)) - 1, 0)


def main():
    global deadline
    progress = {}
    verifying = False

    def result(status, witness, note):
        if progress:
            counts = "; ".join(f"{n} vertices: first {done} of {total}"
                               for n, (done, total) in progress.items())
            checked = (counts + "; both lifts of each twin-free non-path piece satisfying "
                       "the bounds, in increasing case_key order within each size")
        else:
            checked = "No completed pairs of empty boards"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for n in (23, 24):
            roots = cases(n)
            progress[n] = [0, len(roots)]
            for t in roots:
                check_time()
                g = nim(t)
                # The extra path contributes one independent playable edge:
                # both endpoints retain permanently unmarked pendant edges.
                boards = (g, g ^ 1)
                progress[n][0] += 1
                for extra, predicted in enumerate(boards):
                    if (predicted == 0) == ((n - 1 + extra) % 2 == 0):
                        continue
                    verifying = True
                    deadline = START + 880
                    edges = lift(t, extra)
                    for fn in (nim, grundy, outcomes, reverse, kids, cost_parts):
                        fn.cache_clear()
                    m, threads = inspect_tree(edges)
                    actual = direct_value(edges)
                    if actual != predicted or (actual == 0) == (m % 2 == 0):
                        raise ArithmeticError("independent verification disagreed")
                    witness = dict(edges=edges, m=m, thread_lengths=threads,
                                   grundy=actual, winner="second" if actual == 0 else "first")
                    return result("counterexample", witness,
                                  "Direct play on the original tree confirms the parity mismatch.")
        return result("none_found", None, "Both enumerations finished without a parity mismatch.")
    except TimeUp:
        if verifying:
            return result("error", None, "Independent verification did not finish in time.")
        return result("none_found", None, "The timed search stopped at the indicated prefix.")
    except Exception as exc:
        return result("error", None, f"The computation failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
