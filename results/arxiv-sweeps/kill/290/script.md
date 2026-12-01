```python
import time

START = time.monotonic()
DEADLINE = START + 850  # Reserve time for independent verification and output.

import json
from itertools import combinations
from math import gcd


class TimeUp(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def watched(items):
    for item in items:
        poll()
        yield item


def hull(points):
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts

    def chain(seq):
        out = []
        for x, y in watched(seq):
            while len(out) >= 2:
                poll()
                ax, ay = out[-2]
                bx, by = out[-1]
                if (bx - ax) * (y - ay) > (by - ay) * (x - ax):
                    break
                out.pop()
            out.append((x, y))
        return out

    return chain(pts)[:-1] + chain(reversed(pts))[:-1]


def minkowski(p, q):
    # Stream vertex sums. Only the two extremes in each column affect the hull.
    columns = {}
    for ax, ay in watched(p):
        for bx, by in watched(q):
            x, y = ax + bx, ay + by
            lo, hi = columns.get(x, (y, y))
            columns[x] = min(lo, y), max(hi, y)
    return hull((x, y) for x, ends in watched(columns.items()) for y in ends)


def make_h(n):
    h = [(0, 0)]
    # Choose the upper half-plane and the positive horizontal ray.
    for b in watched(range(n + 1)):
        for a in watched(range(1 if b == 0 else -n, n + 1)):
            if gcd(a, b) == 1:
                k = n // max(abs(a), b)
                h = minkowski(h, [(0, 0), (k * a, k * b)])
    return h


def edges(p):
    return zip(p, p[1:] + p[:1])


def bits(lo, hi):
    return ((1 << (hi - lo + 1)) - 1) << lo if lo <= hi else 0


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def tube(p, n, all_boundary):
    xmin = min(x for x, y in p)
    ymin = min(y for x, y in p)
    height = max(y for x, y in p) - ymin + 1
    left, right = [None] * height, [None] * height

    # On a CCW hull an ascending edge is a right boundary (round down);
    # a descending edge is a left boundary (round up). Include both endpoints.
    for (ax, ay), (bx, by) in watched(edges(p)):
        dx, dy = bx - ax, by - ay
        if dy == 0:
            continue
        for y in watched(range(min(ay, by), max(ay, by) + 1)):
            num = dx * (y - ay)
            if dy > 0:
                right[y - ymin] = ax - xmin + num // dy
            else:
                left[y - ymin] = ax - xmin - num // (-dy)

    inside = [bits(lo, hi) for lo, hi in watched(zip(left, right))]
    union = [0] * height
    near = [0] * height

    def rows(y):
        r = y - ymin
        return range(max(0, r - n), min(height, r + n + 1))

    def stripe(x):
        j = x - xmin
        return bits(max(0, j - n), j + n)

    # Strict reading: closed sup-norm distance to ANY vertex, not distance
    # along an incident edge. Only A_n uses all boundary centres.
    if not all_boundary:
        for x, y in watched(p):
            mask = stripe(x)
            for r in watched(rows(y)):
                near[r] |= mask

    slack = 0
    q = 2 * n * n + 2 * n + 1
    for (ax, ay), (bx, by) in watched(edges(p)):
        dx, dy = bx - ax, by - ay
        g = gcd(dx, dy)
        sx, sy = dx // g, dy // g
        for t in watched(range(g)):  # Omit the terminal vertex to avoid duplicates.
            x, y = ax + t * sx, ay + t * sy
            if not all_boundary and not (near[y - ymin] & (1 << (x - xmin))):
                continue
            mask = stripe(x)
            size = 0
            for r in watched(rows(y)):
                local = inside[r] & mask
                size += popcount(local)
                union[r] |= local
            slack += size - q  # Signed, without truncation.
    return sum(popcount(row) for row in watched(union)), slack


def direct(n, vertices):
    """Independent verifier: support inequalities and literal lattice sets."""
    base = vertices is None
    qverts = [(0, 0)] if base else vertices
    normals = {(1, 0), (-1, 0), (0, 1), (0, -1)}

    def add_perpendiculars(x, y):
        g = gcd(x, y)
        if g:
            a, b = y // g, -x // g
            normals.update(((a, b), (-a, -b)))

    generators = []
    for x in watched(range(-n, n + 1)):
        for y in watched(range(-n, n + 1)):
            if y < 0 or (y == 0 and x <= 0) or gcd(abs(x), abs(y)) != 1:
                continue
            k = n // max(abs(x), abs(y))
            generators.append((k * x, k * y))
            add_perpendiculars(x, y)
    for (ax, ay), (bx, by) in watched(combinations(qverts, 2)):
        add_perpendiculars(bx - ax, by - ay)

    # Maximizing a linear form over the defining Minkowski sum separates
    # over its summands. Every edge has an edge summand in its maximizing
    # face, so these normals include every facet normal, even for segment Q.
    planes = {}
    for a, b in watched(normals):
        bound = max(a * x + b * y for x, y in qverts)
        for x, y in watched(generators):
            bound += max(0, a * x + b * y)
        planes[a, b] = bound

    lattice, boundary, corners = set(), [], []
    for x in watched(range(-planes[-1, 0], planes[1, 0] + 1)):
        for y in watched(range(-planes[0, -1], planes[0, 1] + 1)):
            first = None
            corner = False
            for (a, b), bound in watched(planes.items()):
                value = a * x + b * y
                if value > bound:
                    break
                if value == bound:
                    if first is None:
                        first = (a, b)
                    elif a * first[1] != b * first[0]:
                        corner = True
            else:
                lattice.add((x, y))
                if first is not None:
                    boundary.append((x, y))
                if corner:
                    corners.append((x, y))

    union = set()
    slack = 0
    for x, y in watched(boundary):
        if not base:
            for vx, vy in watched(corners):
                if max(abs(vx - x), abs(vy - y)) <= n:
                    break
            else:
                continue
        size = 0
        for u in watched(range(x - n, x + n + 1)):
            for v in watched(range(y - n, y + n + 1)):
                if (u, v) in lattice:
                    union.add((u, v))
                    size += 1
        slack += size - (2 * n * n + 2 * n + 1)
    return len(union), slack


def run():
    global DEADLINE
    counts, complete = {}, set()
    verifying = False

    def result(status, note, witness=None):
        prefixes = [
            "n={}: {}{}".format(n, counts[n], " (all)" if n in complete else "")
            for n in sorted(counts)
        ]
        checked = (
            "Distinct nonpoint hulls of subsets of {0,1,2,3}^2, ordered by "
            "vertex count then lexicographically by the sorted tuple of vertices; "
            "completed prefix lengths: " + (", ".join(prefixes) or "none")
            + "; unlisted n: 0."
        )
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for n in watched(range(1, 5)):
            counts[n] = 0
            h = make_h(n)
            baseline, _ = tube(h, n, all_boundary=True)

            # Each grid hull occurs exactly once as its extreme-point subset.
            # At most two extreme points lie in each of the four columns.
            # Strict reading: nonpoint includes segments of every direction;
            # Q need not be full-dimensional or generated by ball directions.
            for k in watched(range(2, 9)):
                for ids in watched(combinations(range(16), k)):
                    vertices = hull(divmod(i, 4) for i in ids)
                    if len(vertices) != k:
                        continue
                    u, s = tube(minkowski(h, vertices), n, all_boundary=False)
                    if u - s <= baseline + 1:
                        verifying = True
                        DEADLINE = START + 885
                        if (type(n) is not int or n < 1 or len(set(vertices)) < 2
                                or any(len(p) != 2 or any(type(t) is not int for t in p)
                                       for p in vertices)):
                            raise ValueError("candidate outside the conjecture domain")
                        a2, _ = direct(n, None)
                        u2, s2 = direct(n, vertices)
                        if (a2, u2, s2) != (baseline, u, s) or u2 - s2 >= a2 + 2:
                            raise ArithmeticError(
                                "independent verification disagreed at n={}, Q={}: "
                                "search={}, direct={}".format(
                                    n, vertices, (baseline, u, s), (a2, u2, s2)
                                )
                            )
                        counts[n] += 1
                        return result(
                            "counterexample",
                            "Independent lattice enumeration confirms the violation.",
                            dict(n=n, Q=vertices, union_count=u2, slack_sum=s2,
                                 LB_n=u2 - s2, A_n=a2),
                        )
                    counts[n] += 1
            complete.add(n)
        return result("none_found", "No hull in the finite search violated the inequality.")
    except TimeUp:
        if verifying:
            return result("error", "Independent verification timed out before confirming the candidate.")
        return result("none_found", "The search deadline was reached without a violation in the checked prefix.")
    except Exception as exc:
        return result("error", "Computation stopped with {}: {}.".format(type(exc).__name__, exc))


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
