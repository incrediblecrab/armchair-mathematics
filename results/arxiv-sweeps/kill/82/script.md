```python
import time

DEADLINE = time.monotonic() + 880  # Leave time for unwinding and final output.

import json
from functools import lru_cache
from math import comb


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def bits(mask):
    while mask:
        tick()
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def prime_divisors(n):
    result = []
    p = 2
    while p * p <= n:
        tick()
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                tick()
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


# In a connected edge-transitive but not vertex-transitive graph, the
# endpoints of an edge are in different orbits. Those two orbits form the
# bipartition, and regularity gives them equal size m. The full group is
# transitive on each part. An isolated vertex and K2 are not semisymmetric.
#
# The following reduction avoids enumerating arbitrary labelled matrices.
# Let H be the induced (faithful) permutation group on the columns, p the
# largest prime dividing m, and P a Sylow p-subgroup of H. For every column
# x, |P.x| >= |H|_p / |H_x|_p, the p-part of m, by orbit-stabilizer.
# For the sizes searched, either:
#   * m is a p-power: P is transitive, and a central element of order p
#     fixes no column (otherwise by centrality it fixes all columns); or
#   * m=2p with p odd: P has two orbits of size p. Its image on each orbit
#     is cyclic of order p, so P embeds in C_p x C_p. The two proper
#     projection kernels cannot cover P; an element outside both works.
# Thus some column permutation consists of m/p cycles of length p. We can
# label these as consecutive blocks. We DO NOT assume its lift acts freely
# on rows, or even that the lift has order p.
#
# Row transitivity also implies that every distinct row occurs with the
# same multiplicity t. Hence t divides both m and the column sum d.

def search_cost(m, d, p):
    # Number of invariant uniform-multiplicity choices before column balance.
    blocks = m // p
    singles = comb(blocks, d // p) if d % p == 0 else 0
    longs = (comb(m, d) - singles) // p
    total = 0
    for t in range(1, m + 1):
        tick()
        if m % t or d % t:
            continue
        n = m // t
        for j in range(min(longs, n // p) + 1):
            tick()
            s = n - p * j
            if s <= singles:
                total += comb(longs, j) * comb(singles, s)
    return total


def matrices(m, d, p):
    limit = 1 << m
    blocks = tuple(((1 << p) - 1) << i for i in range(0, m, p))
    last = sum(1 << i for i in range(p - 1, m, p))

    @lru_cache(maxsize=128)
    def orbit(x):
        group = [x]
        y = x
        while True:
            tick()
            y = ((y & ~last) << 1) | ((y & last) >> (p - 1))
            if y < x:
                return None  # Only the least mask starts this orbit.
            if y == x:
                break
            group.append(y)
        # Within each block every column gets exactly this contribution.
        inc = tuple(len(group) * (x & b).bit_count() // p for b in blocks)
        return tuple(group), inc

    selected = []

    def fill(t, start, left, need):
        tick()
        if left == 0:
            yield tuple(sorted(selected * t))
            return
        x = start
        while x < limit:
            tick()
            b = x & -x
            u = x + b
            nxt = u | (((u ^ x) // b) >> 2)  # Next mask of weight d.
            item = orbit(x)
            if item is not None:
                rows, inc = item
                rem = left - len(rows)
                if rem >= 0:
                    rest = tuple(a - v for a, v in zip(need, inc))
                    if all(0 <= v <= rem for v in rest):
                        selected.extend(rows)
                        yield from fill(t, nxt, rem, rest)
                        del selected[-len(rows):]
            x = nxt

    for t in range(1, m + 1):
        tick()
        if m % t == 0 and d % t == 0:
            yield from fill(t, (1 << d) - 1, m // t, (d // t,) * len(blocks))


def transpose(rows):
    cols = [0] * len(rows)
    for i, r in enumerate(rows):
        tick()
        for j in bits(r):
            cols[j] |= 1 << i
    return tuple(cols)


def connected(rows, cols):
    reached = frontier = 1
    while frontier:
        tick()
        across = back = 0
        for i in bits(frontier):
            across |= rows[i]
        for j in bits(across):
            back |= cols[j]
        frontier = back & ~reached
        reached |= frontier
    # All columns have positive degree.
    return reached == (1 << len(rows)) - 1


def profile(rows):
    # Side transitivity requires identical intersection profiles on that side.
    first = None
    for x in rows:
        tick()
        key = tuple(sorted((x & y).bit_count() for y in rows))
        if first is None:
            first = key
        elif first != key:
            return None
    return first


def column_maps(src, dst):
    """All column bijections admitting a row bijection; inputs are column masks."""
    m = len(src)
    full = (1 << m) - 1
    path = [0] * m

    def extend(i, free, cells):
        tick()
        if not free:
            yield tuple(path)
            return
        for j in bits(free):
            split = []
            for a, b in cells:
                tick()
                x, y = a & src[i], b & dst[j]
                if x.bit_count() != y.bit_count():
                    break
                if x:
                    split.append((x, y))
                if a != x:
                    split.append((a ^ x, b ^ y))
            else:
                # The paired row cells have identical patterns on all
                # assigned columns. At full depth this condition suffices.
                path[i] = j
                yield from extend(i + 1, free ^ (1 << j), split)

    yield from extend(0, full, [(full, full)])


def maps_exist(a, b):
    return next(column_maps(a, b), None) is not None


def image(mask, perm):
    return sum(1 << perm[i] for i in bits(mask))


def edge_transitive(rows, cols):
    j = next(bits(rows[0]))
    reached = [0] * len(rows)
    for perm in column_maps(cols, cols):
        tick()
        r = image(rows[0], perm)
        for i, target in enumerate(rows):
            if target == r:
                # Every bijection within a cell of identical rows is allowed.
                reached[i] |= 1 << perm[j]
        if tuple(reached) == rows:
            return True
    return False


def automorphisms(rows, cols):
    # Called only after excluding ALL side swaps. Every remaining full-graph
    # automorphism is uniquely a column map and one of these row lifts.
    m = len(rows)
    targets = {}
    for i, r in enumerate(rows):
        targets[r] = targets.get(r, 0) | (1 << i)
    path = [0] * m

    def lifts(i, free, options, colpart):
        tick()
        if not free:
            yield tuple(path) + colpart
            return
        for j in bits(options[i] & free):
            path[i] = j
            yield from lifts(i + 1, free ^ (1 << j), options, colpart)

    for perm in column_maps(cols, cols):
        tick()
        options = [targets[image(r, perm)] for r in rows]
        yield from lifts(0, (1 << m) - 1, options, tuple(m + j for j in perm))


def prime_type(g, primes):
    left = (1 << len(g)) - 1
    order = fixed = 0
    while left:
        tick()
        i = (left & -left).bit_length() - 1
        length = 0
        while left & (1 << i):
            tick()
            left ^= 1 << i
            i = g[i]
            length += 1
        if length == 1:
            fixed += 1
        elif length not in primes or order not in (0, length):
            return None
        else:
            order = length
    return (order, fixed) if order else None


def class_counts(rows, cols):
    # Strict reading: all cycles on the ENTIRE vertex set must have the
    # same length L>1. For p|L, the (L/p)-th power has order p and no
    # fixed vertices, and p divides 2m. Conversely, such a prime-order
    # permutation is itself semiregular.
    primes = prime_divisors(2 * len(rows))
    hist = {}
    nonminimal = set()
    for g in automorphisms(rows, cols):
        tick()
        if g in nonminimal:
            continue
        key = prime_type(g, primes)
        if key is None:
            continue
        for h in automorphisms(rows, cols):
            tick()
            q = [0] * len(g)
            for i, j in enumerate(h):
                q[j] = h[g[i]]  # q = h g h^{-1}
            q = tuple(q)
            if q < g:
                break
            if q > g and len(nonminimal) < 2048:
                nonminimal.add(q)
        else:
            # Exactly one lexicographic minimum per conjugacy class.
            hist[key] = hist.get(key, 0) + 1
    return hist


def verify(matrix):
    """Independent uncoloured, vertex-by-vertex check from the definitions."""
    m = len(matrix)
    n = 2 * m
    adj = [set() for _ in range(n)]
    for i, row in enumerate(matrix):
        tick()
        if len(row) != m:
            raise ValueError("nonsquare witness")
        for j, entry in enumerate(row):
            if type(entry) is not int or entry not in (0, 1):
                raise ValueError("nonbinary witness")
            if entry:
                adj[i].add(m + j)
                adj[m + j].add(i)
    if not m or len({len(a) for a in adj}) != 1:
        raise ValueError("witness is not regular")
    order = [0]
    visited = {0}
    for v in order:
        tick()
        for w in sorted(adj[v]):
            if w not in visited:
                visited.add(w)
                order.append(w)
    if len(visited) != n:
        raise ValueError("witness is disconnected")

    edges = {(v, w) for v in range(n) for w in adj[v] if v < w}
    if not edges:
        raise ValueError("witness has no edges")
    a, b = min(edges)
    edge_images, vertex_images = set(), set()
    f = [-1] * n
    used = [False] * n

    def visit(k):
        tick()
        if k == n:
            vertex_images.add(f[0])
            edge_images.add(tuple(sorted((f[a], f[b]))))
            remaining = set(range(n))
            lengths = set()
            while remaining:
                tick()
                v = next(iter(remaining))
                length = 0
                while v in remaining:
                    tick()
                    remaining.remove(v)
                    length += 1
                    v = f[v]
                lengths.add(length)
            if len(lengths) == 1 and 1 not in lengths:
                raise ValueError("direct verification found a semiregular automorphism")
            return
        v = order[k]
        for w in range(n):  # No prescribed image part.
            tick()
            if used[w]:
                continue
            for u in order[:k]:
                if (u in adj[v]) != (f[u] in adj[w]):
                    break
            else:
                f[v] = w
                used[w] = True
                visit(k + 1)
                used[w] = False
                f[v] = -1

    visit(0)
    if edge_images != edges or len(vertex_images) == n:
        raise ValueError("direct verification rejected semisymmetry")


def search_case(m, d, p, state):
    cache = {}
    saved = 0
    cap = 256

    def duplicate(i, cols, key):
        for other in cache.get(key, ()):
            tick()
            if maps_exist(cols, other):
                return True
        if saved == cap:
            # Exact bounded-memory fallback: replay the earlier prefix,
            # testing both orientations rather than growing the catalogue.
            for j, old in enumerate(matrices(m, d, p)):
                tick()
                if j == i:
                    break
                if maps_exist(cols, transpose(old)) or maps_exist(cols, old):
                    return True
        return False

    for i, rows in enumerate(matrices(m, d, p)):
        tick()
        cols = transpose(rows)
        if connected(rows, cols):
            sr, sc = profile(rows), profile(cols)
            if sr is not None and sc is not None and not duplicate(i, cols, (sr, sc)):
                if saved < cap:
                    cache.setdefault((sr, sc), []).append(cols)
                    cache.setdefault((sc, sr), []).append(rows)
                    saved += 1
                # A connected bipartite graph has a unique unordered
                # bipartition. Isomorphism to the transpose tests for a swap,
                # which is impossible if the two parts are the vertex orbits.
                swap = sr == sc and maps_exist(cols, rows)
                if not swap and edge_transitive(rows, cols):
                    hist = class_counts(rows, cols)
                    if not any(f == 0 for _, f in hist):
                        matrix = [[(r >> j) & 1 for j in range(m)] for r in rows]
                        state["verifying"] = True
                        verify(matrix)
                        state["verifying"] = False
                        state["prefix"] = i + 1
                        return {
                            "matrix": matrix,
                            "prime_order_class_counts": [
                                {"prime_order": q, "fixed_vertices": f,
                                 "number_of_classes": count}
                                for (q, f), count in sorted(hist.items())
                            ],
                        }
        state["prefix"] = i + 1
    return None


def main():
    state = {"prefix": 0, "verifying": False}
    done = []
    active = None
    witness = None
    status = "none_found"
    try:
        plan = []
        for m in range(2, 11):
            p = prime_divisors(m)[-1]
            for d in range(1, m + 1):
                tick()
                plan.append((search_cost(m, d, p), m, d, p))
        for _, m, d, p in sorted(plan):
            tick()
            active = (m, d)
            state["prefix"] = 0
            witness = search_case(m, d, p, state)
            if witness is not None:
                status = "counterexample"
                note = "Independent enumeration verified every defining condition and excluded every semiregular automorphism."
                break
            done.append(active)
            active = None
        else:
            note = "No counterexample exists in the exhausted range."
    except TimeUp:
        if state["verifying"]:
            note = "The time limit interrupted independent verification, so no witness is reported."
        else:
            note = "The search reached its wall-time cutoff."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    if len(done) == sum(range(2, 11)):
        checked = "All connected semisymmetric graphs with equal part size 2<=m<=10 and degree 1<=d<=m."
    else:
        checked = "Exhausted (part size m, degree d): " + str(sorted(done))
        if active is not None:
            checked += (
                f"; at {active} resolved the first {state['prefix']} balanced matrices "
                "in matrices() order: increasing row multiplicity, then lexicographic "
                "order of increasing lists of least cyclic-orbit masks, with column j bit j."
            )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
