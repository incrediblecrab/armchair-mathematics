```python
import time

START = time.monotonic()
DEADLINE = START + 845  # Reserve time for independent verification and output.

import heapq
import itertools
import json
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def swap(x, q):
    y = list(x)
    for j in range(0, 2 * q, 2):
        y[j], y[j + 1] = y[j + 1], y[j]
    return tuple(y)


def vocabulary(n, q):
    # One representative for the WHOLE involution, not one ordering per pair.
    zero = (0,) * n
    seeds = [zero]
    for j in range(n):
        x = tuple(int(i == j) for i in range(n))
        if x >= swap(x, q):
            seeds.append(x)
    yield from seeds
    for code in range(3 ** n):
        tick()
        v = []
        for _ in range(n):
            code, digit = divmod(code, 3)
            v.append((0, 1, -1)[digit])
        x = tuple(v)
        if x not in seeds and x >= swap(x, q):
            yield x


@lru_cache(maxsize=512)
def representative(n, q, index):
    for j, x in enumerate(vocabulary(n, q)):
        tick()
        if j == index:
            return x
    raise ArithmeticError("orbit index out of bounds")


def selections(stop, count, start=0):
    # Unlike combinations(range(stop), count), do not pool the vocabulary.
    tick()
    if not count:
        yield ()
        return
    for j in range(start, stop - count + 1):
        tick()
        for tail in selections(stop, count - 1, j + 1):
            tick()
            yield (j,) + tail


def full_dimension(vertices):
    basis = {}
    for x in vertices:
        tick()
        v = x + (1,)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = v
                break
            u = basis[j]
            v = tuple(u[j] * a - v[j] * b for a, b in zip(v, u))
        if len(basis) == len(v):
            return True
    return False


def determinant(rows):
    n = len(rows)
    if n == 1:
        return rows[0][0]
    if n == 2:
        return rows[0][0] * rows[1][1] - rows[0][1] * rows[1][0]
    a = [list(row) for row in rows]
    sign = previous = 1
    for j in range(n - 1):
        tick()
        r = next((r for r in range(j, n) if a[r][j]), None)
        if r is None:
            return 0
        if r != j:
            a[r], a[j] = a[j], a[r]
            sign = -sign
        pivot = a[j][j]
        for r in range(j + 1, n):
            for c in range(j + 1, n):
                a[r][c] = (pivot * a[r][c] - a[r][j] * a[j][c]) // previous
        previous = pivot
    return sign * a[-1][-1]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@lru_cache(maxsize=4096)
def plane(points):
    d = len(points[0])
    rows = [tuple(a - b for a, b in zip(x, points[0])) for x in points[1:]]
    normal = [(-1) ** j * determinant([r[:j] + r[j + 1:] for r in rows])
              for j in range(d)]
    g = 0
    for a in normal:
        g = gcd(g, a)
    if not g:
        return None
    a = tuple(x // g for x in normal)
    return a, dot(a, points[0])


def supporting(vertices):
    # Every facet of a full-dimensional hull contains d affinely independent
    # input points. Keep its closed supporting halfspace, including the facet.
    for face in itertools.combinations(vertices, len(vertices[0])):
        tick()
        f = plane(face)
        if f is None:
            continue
        a, b = f
        values = [dot(a, x) for x in vertices]
        if max(values) <= b:
            yield a, b
        elif min(values) >= b:
            yield tuple(-v for v in a), -b


def bounded_stream(factory):
    # On overflow replay the generator, never truncate the mathematical test.
    seen = set()
    for item in factory():
        tick()
        seen.add(item)
        if len(seen) > 512:
            return factory
    items = tuple(sorted(seen))
    return lambda: iter(items)


def counter(vertices, facets, q):
    # Substitute x[2j+1] = x[2j] in the actual inequalities of P. The
    # remaining coordinates parametrize the entire fixed lattice integrally.
    n = len(vertices[0])
    axes = tuple(range(0, 2 * q, 2)) + tuple(range(2 * q, n))
    lo = tuple(min(x[j] for x in vertices) for j in axes)
    hi = tuple(max(x[j] for x in vertices) for j in axes)
    d = len(axes)

    def raw_rows():
        for normal, b in facets():
            tick()
            a = tuple(normal[j] + normal[j + 1] if j < 2 * q else normal[j]
                      for j in axes)
            tail = [0] * d
            for j in reversed(range(d)):
                tail[j] = b
                b -= min(a[j] * lo[j], a[j] * hi[j])
            yield a, tuple(tail)

    rows = bounded_stream(raw_rows)

    def count(k):
        if not k:
            return 1
        prefix = []

        def visit(j):
            tick()
            low, high = k * lo[j], k * hi[j]
            for a, tail in rows():
                tick()
                # Allow the most favorable box coordinates after j. At the
                # last coordinate this is the exact integer interval.
                rhs = k * tail[j] - dot(a, prefix)
                if a[j] > 0:
                    high = min(high, rhs // a[j])
                elif a[j] < 0:
                    low = max(low, -(rhs // (-a[j])))
                elif rhs < 0:
                    return 0
                if high < low:
                    return 0
            if j + 1 == d:
                return high - low + 1
            total = 0
            for v in range(low, high + 1):
                tick()
                prefix.append(v)
                total += visit(j + 1)
                prefix.pop()
            return total

        return visit(0)

    return count


def numerator(count, power, step, degree):
    counts = []
    out = []
    for k in range(degree + 1):
        tick()
        counts.append(count(k))
        out.append(sum((-1) ** j * comb(power, j) * counts[k - step * j]
                       for j in range(min(power, k // step) + 1)))
    return out


def test(vertices, n, q):
    # Strict domain: P is full dimensional in the height-one slice, sigma
    # preserves it setwise, and p INCLUDES the height axis. No effectiveness
    # or polynomiality test on the equivariant numerator is imposed.
    p = n + 1 - q
    facets = bounded_stream(lambda: supporting(vertices))
    h = numerator(counter(vertices, facets, 0), n + 1, 1, n)
    H = numerator(counter(vertices, facets, q), p, 2, 2 * p - 1)

    # R is the convex hull of the orbit averages, hence has denominator
    # dividing 2 and dimension p-1. Ehrhart's degree bounds are n and
    # 2p-1 respectively; n+p-q = 2p-1, so all later differences are zero.
    s = p - q
    for i, rhs in enumerate(H):
        tick()
        diff = sum(comb(s, i - j) * h[j]
                   for j in range(max(0, i - s), min(i, n) + 1)) - rhs
        if diff < 0:
            return i, diff
    return None


# Independent verifier: no supporting planes, determinants, search counts,
# or numerator routine. Membership is a union of closed Caratheodory
# simplices, tested by rational barycentric coordinates.
def simplices(vertices):
    d = len(vertices[0]) + 1
    for ids in itertools.combinations(range(len(vertices)), d):
        tick()
        cols = [vertices[j] + (1,) for j in ids]
        a = [[Fraction(x) for x in row] +
             [Fraction(int(i == j)) for j in range(d)]
             for i, row in enumerate(zip(*cols))]
        for j in range(d):
            tick()
            r = next((r for r in range(j, d) if a[r][j]), None)
            if r is None:
                break
            a[j], a[r] = a[r], a[j]
            pivot = a[j][j]
            a[j] = [v / pivot for v in a[j]]
            for r in range(d):
                if r != j and a[r][j]:
                    f = a[r][j]
                    a[r] = [v - f * w for v, w in zip(a[r], a[j])]
        else:
            rows = []
            for row in a:
                scale = 1
                for v in row[d:]:
                    scale = scale // gcd(scale, v.denominator) * v.denominator
                rows.append(tuple(int(v * scale) for v in row[d:]))
            yield ids, tuple(rows)


def verify(points, n, q, i, expected):
    extreme = set(range(len(points)))
    for ids, rows in simplices(points):
        tick()
        for j in tuple(extreme):
            if j not in ids and all(dot(r, points[j] + (1,)) >= 0 for r in rows):
                extreme.remove(j)
    vertices = tuple(points[j] for j in sorted(extreme))
    if not vertices or any(swap(v, q) not in vertices for v in vertices):
        raise ArithmeticError("independent vertex or symmetry check failed")
    bases = bounded_stream(lambda: (rows for _, rows in simplices(vertices)))
    if next(bases(), None) is None:
        raise ArithmeticError("independent affine-dimension check failed")

    ordinary, fixed = [1], [1]
    for k in range(1, i + 1):
        tick()
        box = [range(k * min(v[j] for v in vertices),
                     k * max(v[j] for v in vertices) + 1) for j in range(n)]
        left, right = box[-1].start, box[-1].stop - 1
        whole = (1 << len(box[-1])) - 1
        total = invariant = 0
        # product streams prefixes; its input pools are only n-1 short axes.
        for prefix in itertools.product(*box[:-1]):
            tick()
            mask = 0
            for rows in bases():
                tick()
                low, high = left, right
                for r in rows:
                    b = dot(r, prefix) + r[-1] * k
                    a = r[-2]
                    if a > 0:
                        low = max(low, -(b // a))
                    elif a < 0:
                        high = min(high, b // (-a))
                    elif b < 0:
                        high = low - 1
                    if high < low:
                        break
                if low <= high:
                    mask |= ((1 << (high - low + 1)) - 1) << (low - left)
                if mask == whole:
                    break
            length = bin(mask).count("1")
            total += length
            if all(prefix[j] == prefix[j + 1]
                   for j in range(0, 2 * q, 2) if j + 1 < n - 1):
                if 2 * q < n:
                    invariant += length
                elif left <= prefix[-1] <= right:
                    invariant += (mask >> (prefix[-1] - left)) & 1
        ordinary.append(total)
        fixed.append(invariant)

    # Extract the requested coefficient directly from the two defining
    # series, even counting kP through i when i exceeds n.
    p = n + 1 - q
    diff = 0
    for k in range(i + 1):
        tick()
        for b in range(p - q + 1):
            a = i - k - b
            if 0 <= a <= n + 1:
                diff += ordinary[k] * comb(p - q, b) * (-1) ** a * comb(n + 1, a)
        a, rem = divmod(i - k, 2)
        if rem == 0 and a <= p:
            diff -= fixed[k] * (-1) ** a * comb(p, a)
    if diff != expected or diff >= 0:
        raise ArithmeticError("independent coefficient check failed")
    return {
        "vertices": [v + (1,) for v in vertices],
        "height_coordinate_0_based": n,
        "sigma_output_coordinate_indices_0_based": swap(tuple(range(n + 1)), q),
        "n": n, "p": p, "q": q, "i": i, "coefficient_difference": diff,
    }


def search():
    global DEADLINE
    last = {}
    tested = 0
    witness = None
    verifying = False
    jobs = []

    def queue(n, q, m, j):
        p = n + 1 - q
        if j >= (3 ** n + 3 ** (n - q)) // 2:
            return
        # Cheapest estimated batches first: number of orbit sets times a
        # facet-enumeration estimate. The first p orbits form the unit simplex.
        vmax = min(2 * m, n + 1 + 2 * (j + 1 - p))
        work = comb(j, m - 1) * comb(vmax, n) * (n + 1) ** 2
        heapq.heappush(jobs, (work, n, q, m, j))

    try:
        for n in range(3, 8):
            for q in range(1, n // 2 + 1):
                # Fewer than p orbit averages cannot span the fixed slice.
                for m in range(n + 1 - q, n + 3):
                    queue(n, q, m, m - 1)

        while jobs and witness is None:
            tick()
            _, n, q, m, j = heapq.heappop(jobs)
            for prefix in selections(j, m - 1):
                tick()
                ids = prefix + (j,)
                points = set()
                for a in ids:
                    x = representative(n, q, a)
                    points.update((x, swap(x, q)))
                vertices = tuple(sorted(points))
                if full_dimension(vertices):
                    bad = test(vertices, n, q)
                    if bad is not None:
                        verifying = True
                        DEADLINE = START + 888
                        witness = verify(vertices, n, q, *bad)
                        verifying = False
                    tested += 1
                last[n, q, m] = ids
                if witness is not None:
                    break
            queue(n, q, m, j + 1)

        if witness is None:
            status, note = "none_found", "The finite search family was exhausted."
        else:
            status, note = "counterexample", "Independent lattice counts verify the negative coefficient."
    except OutOfTime:
        if verifying:
            status, note = "error", "Independent verification did not finish before the deadline."
        else:
            status, note = "none_found", "The timed search found no violation in the completed prefixes."
    except Exception as exc:
        status, note = "error", f"Search failed with {type(exc).__name__}: {exc}."

    cursors = "; ".join(f"{n},{q},{m}:{','.join(map(str, ids))}"
                        for (n, q, m), ids in sorted(last.items()))
    checked = (
        f"{tested} full-dimensional orbit sets (not deduplicated hulls); "
        "n=3..7, q=1..floor(n/2), m=p..n+2. For each listed n,q,m, all "
        "increasing m-tuples through the inclusive cursor, ordered by largest "
        "ID then lexicographically by the rest; unlisted streams empty. "
        "IDs are zero-based: zero, then positive unit vectors in coordinate "
        "order, then ternary codes in increasing order (least significant digit "
        "at coordinate 0; digits map to 0,1,-1), omitting repeats and retaining "
        "only x>=sigma(x) lexicographically throughout. Sigma exchanges adjacent "
        "pairs starting at coordinate 0. Lower-dimensional sets are excluded. "
        "Cursors: " + (cursors or "empty")
    )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
