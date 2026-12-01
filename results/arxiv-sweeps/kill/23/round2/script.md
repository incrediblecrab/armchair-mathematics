```python
import time

START = time.monotonic()
DEADLINE = START + 770

import json
from functools import lru_cache
from itertools import combinations


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


# Each pair (a,b) denotes a segment of length a*q+b, for every integer q >= 1.
BASES = (
    ((0, 1), (1, 0)),
    ((0, 1), (1, 0), (1, 1)),
    ((0, 1), (0, 2), (1, 0)),
    ((0, 1), (1, 0), (2, 1)),
    ((0, 2), (1, 1), (3, 0)),
    ((0, 1), (0, 3), (1, 0), (1, 2)),
    ((0, 1), (0, 2), (0, 5), (1, 0), (2, 1)),
)


def positive_compositions(n, k):
    for cuts in combinations(range(1, n), k - 1):
        tick()
        ends = (0,) + cuts + (n,)
        yield tuple(y - x for x, y in zip(ends, ends[1:]))


@lru_cache(None)
def layouts(m, k):
    # Suppress degree-two vertices. With k hubs there are at least k+2
    # leaves, so m >= 2*k+1. For m <= 10 the hub core is a path or a claw.
    cores = [tuple(range(-1, k - 1))]
    if k == 4:
        cores.append((-1, 0, 0, 0))
    result = []
    for parent in cores:
        degree = [0] * k
        for i in range(1, k):
            degree[i] += 1
            degree[parent[i]] += 1
        minimum = [max(0, 3 - d) for d in degree]
        spare = m - (k - 1) - sum(minimum)
        for parts in positive_compositions(spare + k, k):
            counts = tuple(a + b - 1 for a, b in zip(minimum, parts))
            # Edge order: core edges first, then pendant arms grouped by hub.
            ordered = [False] * (k - 1)
            for c in counts:
                if c:
                    ordered.extend([False] + [True] * (c - 1))
            result.append((parent, counts, tuple(ordered)))
    return tuple(result)


def placements(D, k):
    types = sorted(set(D))
    left = [D.count(t) for t in types]
    m = len(D)
    slots = [None] * m
    for parent, counts, ordered in layouts(m, k):
        def fill(i, last):
            tick()
            if i == m:
                yield parent, counts, tuple(slots)
                return
            for j in range(last if ordered[i] else 0, len(types)):
                if left[j]:
                    left[j] -= 1
                    slots[i] = types[j]
                    yield from fill(i + 1, j)
                    left[j] += 1

        yield from fill(0, 0)


def leaf_excess(parent, counts, w):
    # Orient segments away from a source. Each length t contributes
    # t*(t+1)/2 plus t times the distance to its near endpoint. The sum
    # of triangular terms is common to every source and every realization.
    k = len(parent)
    total = sum(w)
    sub = []
    pos = k - 1
    for c in counts:
        sub.append(sum(w[pos:pos + c]))
        pos += c
    root = 0
    for i in range(k - 1, 0, -1):
        t = w[i - 1]
        root += t * sub[i]
        sub[parent[i]] += t + sub[i]
    hub = [root]
    for i in range(1, k):
        t = w[i - 1]
        hub.append(hub[parent[i]] + t * (total - t - 2 * sub[i]))

    pos = k - 1
    out = []
    for h, c in enumerate(counts):
        for t in w[pos:pos + c]:
            out.append(hub[h] + t * (total - t))
        pos += c
    return out


def profile(parent, counts, spec):
    # Bilinearity of leaf_excess makes interpolation exact. Interpolate
    # each individual leaf, never the maximum of the leaves.
    rows = [leaf_excess(parent, counts, [a*x + b for a, b in spec])
            for x in (0, 1, -1)]
    return tuple(sorted({((p + n) // 2 - c, (p - n) // 2, c)
                         for c, p, n in zip(*rows)}))


def value(p, x):
    return (p[0] * x + p[1]) * x + p[2]


from math import isqrt


def bowl(a, b, c, lo, hi):
    # For a>0, a*x^2+b*x+c <= 0 iff (2*a*x+b)^2 <= discriminant.
    disc = b*b - 4*a*c
    if disc < 0:
        return None
    r = isqrt(disc)
    lo = max(lo, -((r + b) // (2*a)))
    hi = min(hi, (r - b) // (2*a))
    return (lo, hi) if lo <= hi else None


def le_ranges(p, g, lo, hi):
    """Integer subintervals on which p(x) <= g(x), including isolated ties."""
    a, b, c = (p[i] - g[i] for i in range(3))
    if a == 0:
        if b > 0:
            hi = min(hi, (-c) // b)
        elif b < 0:
            lo = max(lo, -((-c) // (-b)))
        elif c > 0:
            return []
        return [(lo, hi)] if lo <= hi else []
    if a > 0:
        interval = bowl(a, b, c, lo, hi)
        return [interval] if interval else []
    # Remove the integers where p-g >= 1.
    gap = bowl(-a, -b, 1 - c, lo, hi)
    if gap is None:
        return [(lo, hi)]
    return ([(lo, gap[0] - 1)] if lo < gap[0] else []) + (
        [(gap[1] + 1, hi)] if gap[1] < hi else [])


def first_competitive(candidate, competitor, lo, hi):
    # max(candidate) <= max(competitor) iff some competitor leaf
    # simultaneously dominates all candidate leaves.
    first = None
    for g in competitor:
        tick()
        cells = [(lo, hi)]
        for p in candidate:
            cells = [piece for l, h in cells for piece in le_ranges(p, g, l, h)]
            if not cells:
                break
        if cells:
            first = cells[0][0]
            if first == lo:
                break
            hi = first - 1
    return first


def skeleton_edges(parent, counts, w):
    k = len(parent)
    edges = [(parent[i], i, w[i - 1]) for i in range(1, k)]
    for h, c in enumerate(counts):
        for _ in range(c):
            j = len(edges)
            edges.append((h, j + 1, w[j]))
    return edges


def definition_score(edges):
    # Independent of the interpolation and rerooting code. Visit every
    # segment from each leaf and sum the arithmetic progression of actual
    # unit-vertex distances on that segment, excluding its near endpoint.
    adj = [[] for _ in range(len(edges) + 1)]
    for u, v, t in edges:
        adj[u].append((v, t))
        adj[v].append((u, t))
    worst = 0
    for s, neighbors in enumerate(adj):
        if len(neighbors) != 1:
            continue
        tick()
        stack = [(s, -1, 0)]
        score = 0
        while stack:
            v, prev, d = stack.pop()
            for u, t in adj[v]:
                if u != prev:
                    score += t * (2*d + t + 1) // 2
                    stack.append((u, v, d + t))
        worst = max(worst, score)
    return worst


def literal_check(edges, D, branches, expected):
    adj = [[] for _ in range(len(edges) + 1)]
    for u, v, length in edges:
        if length < 1:
            raise ValueError("nonpositive segment")
        for _ in range(1, length):
            tick()
            z = len(adj)
            adj.append([u])
            adj[u].append(z)
            u = z
        adj[u].append(v)
        adj[v].append(u)

    n = len(adj)
    if n < 2 or sum(map(len, adj)) != 2*(n - 1) or n != 1 + sum(D):
        raise ValueError("wrong order or edge count")
    ends = [i for i in range(n) if len(adj[i]) != 2]
    if sum(len(adj[i]) >= 3 for i in ends) != branches or branches < 3:
        raise ValueError("wrong branch count")
    lengths = []
    for s in ends:
        for v in adj[s]:
            p, t = s, 1
            while len(adj[v]) == 2:
                tick()
                u, z = adj[v]
                p, v = v, z if u == p else u
                t += 1
            if s < v:
                lengths.append(t)
    if sorted(lengths) != sorted(D):
        raise ValueError("wrong segment multiset")

    # A nonleaf cannot maximize transmission: some component at it has
    # size < n/2 (or, for two equal halves, their sum would be n, not n-1).
    # Stepping toward that component increases transmission by n-2*size.
    sources = range(n) if n <= 200 else [s for s in ends if len(adj[s]) == 1]
    worst = 0
    for s in sources:
        tick()
        dist = [-1] * n
        dist[s] = 0
        queue = [s]
        for v in queue:
            tick()
            for u in adj[v]:
                if dist[u] == -1:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        if len(queue) != n:
            raise ValueError("disconnected expansion")
        worst = max(worst, sum(dist))
    if worst != expected:
        raise ValueError("literal distance sum disagrees")


def certify(D, q, predicted_good):
    global DEADLINE
    DEADLINE = START + 880
    numeric = tuple(a*q + b for a, b in D)
    m = len(D)
    best_good = best_bad = winner = None
    for k in range(1, (m - 1)//2 + 1):
        for par, counts, w in placements(numeric, k):
            tick()
            score = definition_score(skeleton_edges(par, counts, w))
            if k <= 2:
                best_good = score if best_good is None else min(best_good, score)
            elif best_bad is None or score < best_bad:
                best_bad, winner = score, (par, counts, w)

    base = sum(t*(t+1)//2 for t in numeric)
    if best_good != predicted_good + base or best_bad > best_good:
        raise ValueError("independent global minimization disagrees")
    par, counts, w = winner
    # Match repeated numerical lengths back to affine segments even when
    # distinct affine functions happen to coincide at the winning q.
    pool = list(D)
    spec = []
    for t in w:
        j = next(i for i, (a, b) in enumerate(pool) if a*q + b == t)
        spec.append(pool.pop(j))
    polys = profile(par, counts, spec)
    for x in sorted({1, q}):
        weights = [a*x + b for a, b in spec]
        edges = skeleton_edges(par, counts, weights)
        score = definition_score(edges)
        if score != (sum(t*(t+1)//2 for t in weights)
                     + max(value(p, x) for p in polys)):
            raise ValueError("leaf polynomials disagree with distances")
        literal_check(edges, [a*x + b for a, b in D], len(par), score)
    return {
        "q": q, "D": sorted(numeric, reverse=True), "branch_vertices": len(par),
        "weighted_skeleton_edges": skeleton_edges(par, counts, w),
        "edge_convention": "Replace each [u,v,t] by a path of t unit edges with fresh interior vertices.",
        "minimum_max_distance_sum": best_bad,
        "minimum_with_one_or_two_branches": best_good,
        "remoteness_denominator": sum(numeric),
    }


def search_family(D, progress):
    m = len(D)
    good = set()
    for k in (1, 2):
        for layout in placements(D, k):
            tick()
            good.add(profile(*layout))
            progress["low_branch_placements"] += 1
    cache = {}

    def best_at(x):
        if x not in cache:
            best, tree = None, None
            for leaves in good:
                tick()
                score = max(value(p, x) for p in leaves)
                if best is None or (score, leaves) < (best, tree):
                    best, tree = score, leaves
            cache[x] = best, tree
        return cache[x]

    # Every leaf excess is a sum of products of distinct segment pairs,
    # each appearing at most once (ancestor-descendant pairs). Coefficients
    # are nonnegative and at most H. Differences therefore have coefficients
    # of magnitude <= H and nonzero leading coefficient of magnitude >= 1.
    # By the polynomial root bound all leaf orderings stabilize by H+2.
    H = sum(a + b for a, b in D)**2
    for k in range(3, (m - 1)//2 + 1):
        for layout in placements(D, k):
            tick()
            candidate = profile(*layout)
            x = 1
            while True:
                tick()
                minimum, competitor = best_at(x)
                r = first_competitive(candidate, competitor, x, H + 2)
                if r is None:
                    break
                if r == x:
                    # This tree need not itself minimize: a different
                    # high-branch tree may be even better. Find a minimizer.
                    progress["certifying_q"] = x
                    return certify(D, x, minimum)
                # The single valid competitor excludes every skipped integer.
                x = r
            progress["high_branch_placements_excluded_for_all_q"] += 1
    return None


def main():
    blocks = []
    progress = None
    status, witness = "none_found", None
    note = "No minimizer with three or more branch vertices occurred in the completed coverage."
    try:
        # Start each order with two-scale families; then introduce offsets,
        # unequal slopes, and fixed short arms to break placement symmetries.
        for basis in BASES:
            for m in (7, 8, 9, 10):
                block = {"m": m, "affine_basis": basis, "completed_vectors": 0}
                blocks.append(block)
                for mult in positive_compositions(m, len(basis)):
                    progress = {"multiplicities": mult, "low_branch_placements": 0,
                                "high_branch_placements_excluded_for_all_q": 0}
                    D = tuple(t for t, c in zip(basis, mult) for _ in range(c))
                    witness = search_family(D, progress)
                    if witness is not None:
                        status = "counterexample"
                        note = "Independent minimization over all realizations and literal unit-edge distances confirm the witness."
                        break
                    block["completed_vectors"] += 1
                    progress = None
                if witness is not None:
                    break
            if witness is not None:
                break
    except Deadline:
        if progress and "certifying_q" in progress:
            status = "error"
            note = "The verification deadline expired before a candidate could be certified."
        else:
            note = "The search stopped at its time limit without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"Search or verification failed ({type(exc).__name__}: {exc})."

    checked = (
        "In each block, all realizations and ties for every integer q>=1, for the "
        "first completed_vectors positive multiplicity vectors summing to m in "
        "lexicographic order; basis [a,b] means length a*q+b. Blocks: "
        + json.dumps(blocks, separators=(",", ":"))
    )
    if progress is not None:
        checked += ("; additional work in the next vector of the last block "
                    "(placement prefixes in generator order): "
                    + json.dumps(progress, separators=(",", ":")))
    if witness is not None:
        checked += "; all realizations of the witness D independently minimized"
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
