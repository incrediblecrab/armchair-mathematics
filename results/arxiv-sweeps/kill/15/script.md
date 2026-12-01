```python
import time

START = time.monotonic()
SEARCH_DEADLINE = START + 870
VERIFY_DEADLINE = START + 892

import json
from itertools import combinations, permutations


class BudgetReached(Exception):
    pass


def check_time():
    if time.monotonic() >= SEARCH_DEADLINE:
        raise BudgetReached


def skeletons(n, pairs):
    # s records the unordered pairs carrying exactly one arc. Mark its
    # entire relabeling orbit so that only the least s is yielded.
    m = len(pairs)
    index = {}
    for k, (u, v) in enumerate(pairs):
        index[u, v] = index[v, u] = k

    actions = []
    for i, p in enumerate(permutations(range(n))):
        if i % 512 == 0:
            check_time()
        move = tuple(index[p[u], p[v]] for u, v in pairs)
        reverse = 0
        if n <= 6:
            reverse = sum(1 << k for k, (u, v) in enumerate(pairs)
                          if p[u] > p[v])
        actions.append((move, reverse))

    seen = bytearray((1 << m) // 8)
    for block in range(len(seen)):
        if block % 8192 == 0:
            check_time()
        while seen[block] != 255:
            check_time()
            free = 255 ^ seen[block]
            s = 8 * block + (free & -free).bit_length() - 1
            ones = tuple(k for k in range(m) if (s >> k) & 1)
            stabilizer = []
            for move, reverse in actions:
                image = sum(1 << move[k] for k in ones)
                seen[image >> 3] |= 1 << (image & 7)
                if n <= 6 and image == s:
                    stabilizer.append((move, reverse & s))
            yield s, stabilizer


def bit_columns(m):
    # Bit j of column k is bit k of assignment j.
    width = min(m, 15)
    lanes = 1 << width
    columns = []
    for k in range(width):
        run = 1 << k
        x = ((1 << run) - 1) << run
        span = 2 * run
        while span < lanes:
            x |= x << span
            span *= 2
        columns.append(x)
    return lanes, (1 << lanes) - 1, columns


def representative_lanes(columns, universe, stabilizer):
    # Through n=6, require c <= p(c) for every permutation fixing s.
    # Above n=6, testing redundant lanes is cheaper than filtering them.
    keep = universe
    for move, flips in stabilizer:
        image = [0] * len(columns)
        for k, dest in enumerate(move):
            x = columns[k]
            image[dest] = universe ^ x if (flips >> k) & 1 else x
        le = universe
        for x, y in zip(columns, image):  # More significant bits override.
            if x != y:
                le = (y & ~x) | (le & ~(x ^ y))
        keep &= le
    return keep


def subset_plan(n):
    count = 1 << n
    top = count - 1
    vertices = [tuple(v for v in range(n) if (a >> v) & 1)
                for a in range(count)]
    inside = [[[] for _ in range(n + 1)] for _ in range(count)]
    for a in range(count):
        t = a
        while t:
            inside[a][len(vertices[t])].append(t)
            t = (t - 1) & a

    orders = {}
    for ell in range(4, n):
        for q in range(2, ell // 2 + 1):
            r = ell - q
            masks = (a for a in range(count) if q != r or a < (top ^ a))
            orders[ell, q] = sorted(
                masks, key=lambda a: len(inside[a][q + 1])
                + len(inside[top ^ a][r + 1])
            )
    return vertices, inside, orders


def test_batch(n, pairs, s, columns, universe, active, plan):
    vertices, inside, orders = plan
    count = len(vertices)
    top = count - 1
    arc = [[0] * n for _ in range(n)]
    for k, (u, v) in enumerate(pairs):
        x = columns[k]
        arc[u][v] = x
        arc[v][u] = universe ^ x if (s >> k) & 1 else x

    # Each integer is a bitset of digraphs. ends[a][v] means a path
    # visits exactly a and ends at v; removing v gives the recurrence.
    ends = [[0] * n for _ in range(count)]
    path = [0] * count
    layer = [0] * (n + 1)
    for a in range(1, count):
        for v in vertices[a]:
            prev = a ^ (1 << v)
            x = 0 if prev else active
            for u in vertices[prev]:
                x |= ends[prev][u] & arc[u][v]
            ends[a][v] = x
            path[a] |= x
        layer[len(vertices[a])] |= path[a]

    # Lengths below 4 have no interior q. For length n, taking any q
    # vertices works by cardinality alone.
    if not (layer[4] & ~layer[n]):
        return None

    cache = [[None] * count for _ in range(n + 1)]

    def has_path(a, k):
        x = cache[k][a]
        if x is None:
            x = 0
            for t in inside[a][k]:
                x |= path[t]
            cache[k][a] = x
        return x

    hit = None
    for (ell, q), masks in orders.items():
        # A longer path always contains a path of length ell+1.
        bad = layer[ell] & ~layer[ell + 1]
        if not bad:
            continue
        for a in masks:
            # Keep only graphs for which this particular partition fails.
            bad &= has_path(a, q + 1) | has_path(top ^ a, ell - q + 1)
            if not bad:
                break
        if bad and hit is None:
            hit = ((bad & -bad).bit_length() - 1, ell, q)
    return hit


def verify(w):
    # Independent of the subset DP: use only the explicit witness and
    # test vertex permutations directly against its arc list.
    vs = tuple(range(w["n"]))
    edges = set(map(tuple, w["arcs"]))
    if len(edges) != len(w["arcs"]) or any(
        u == v or u not in vs or v not in vs for u, v in edges
    ):
        raise ValueError("invalid witness arc list")

    def longest(part):
        for k in range(len(part), 0, -1):
            if time.monotonic() >= VERIFY_DEADLINE:
                raise RuntimeError("independent verification timed out")
            for p in permutations(part, k):
                if all(e in edges for e in zip(p, p[1:])):
                    return k
        return 0

    ell = longest(vs)
    q = w["q"]
    if ell != w["lambda"] or not 2 <= q <= ell - 2:
        raise ValueError("independent length or parameter check failed")
    for size in range(len(vs) + 1):
        for a in combinations(vs, size):
            if longest(a) <= q:
                b = tuple(v for v in vs if v not in a)
                if longest(b) <= ell - q:
                    raise ValueError("independent verification found a partition")


def search():
    done = 3  # Vacuous orders.
    frontier = None

    def report(status, witness, note):
        checked = f"All loopless digraphs of orders 0 through {done}"
        if frontier is not None:
            n, s, c = frontier
            checked += (
                f"; at order {n}, all classes whose lexicographically least "
                f"(s,c) over vertex relabelings is < ({s},{c}), where bit k "
                "indexes the zero-based kth lexicographic pair 0<=u<v<n, "
                "s_k denotes exactly one arc on that pair and c_k denotes u->v"
            )
        checked += "; all 2<=q<=lambda(D)-2, using part exchange above half."
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for n in range(4, 9):
            check_time()
            frontier = (n, 0, 0)
            pairs = tuple(combinations(range(n), 2))
            m = len(pairs)
            plan = subset_plan(n)
            lanes, universe, low = bit_columns(m)
            classes = 0

            for s, stabilizer in skeletons(n, pairs):
                for base in range(0, 1 << m, lanes):
                    frontier = (n, s, base)
                    check_time()
                    columns = low + [
                        universe if (base >> k) & 1 else 0
                        for k in range(len(low), m)
                    ]
                    active = representative_lanes(columns, universe, stabilizer)
                    if n <= 6:
                        classes += bin(active).count("1")
                    hit = test_batch(n, pairs, s, columns, universe, active, plan)
                    if hit is not None:
                        lane, ell, q = hit
                        c = base + lane
                        arcs = []
                        for k, (u, v) in enumerate(pairs):
                            if (c >> k) & 1:
                                arcs.append([u, v])
                            if ((s ^ c) >> k) & 1:
                                arcs.append([v, u])
                        w = dict(n=n, arcs=arcs, q=q, **{"lambda": ell})
                        verify(w)
                        frontier = (n, s, base + lanes)
                        return report(
                            "counterexample", w,
                            "Independent permutation enumeration confirmed that every partition fails."
                        )
                    frontier = (n, s, base + lanes)

            if n <= 6 and classes != {4: 218, 5: 9608, 6: 1540944}[n]:
                raise RuntimeError(f"isomorphism class count mismatch at order {n}")
            done, frontier = n, None

        return report("none_found", None, "The bounded exhaustive search finished.")
    except BudgetReached:
        return report("none_found", None, "The time cutoff was reached; only completed batches are reported.")
    except Exception as exc:
        return report("error", None, f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
