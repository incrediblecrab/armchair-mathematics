```python
#!/usr/bin/env python3
import time

START = time.monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 890

import json
from functools import lru_cache
from itertools import combinations
from math import comb, gcd

pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def check_time(limit=SEARCH_END):
    if time.monotonic() >= limit:
        raise Deadline


@lru_cache(None)
def filled_supports(c, r, k):
    # Inclusion-exclusion: k occupied cells, no empty row or column.
    return sum(
        (-1) ** (i + j) * comb(c, i) * comb(r, j) * comb((c - i) * (r - j), k)
        for i in range(c + 1) for j in range(r + 1)
    )


def job_cost(w, h, k):
    # Exact candidate count after axis-parity and bounding-box tests.
    return sum(
        comb(w - 1, c - 2) * comb(h - 1, r - 2) * filled_supports(c, r, k)
        for c in range(2, w + 2, 2) for r in range(2, h + 2, 2)
    )


@lru_cache(None)
def row_tables(width):
    # Bit m of a domain represents the possible row mask m.
    count = 1 << width
    universe = (1 << count) - 1
    columns = [
        sum(1 << m for m in range(count) if (m >> x) & 1)
        for x in range(width)
    ]
    by_size = [0] * (width + 1)
    odd_dot = [0] * count
    supersets = [universe] * count
    first = 0
    opposite = [0] * count
    for m in range(count):
        bit = 1 << m
        by_size[pop(m)] |= bit
        if m:
            low = m & -m
            column = columns[low.bit_length() - 1]
            odd_dot[m] = odd_dot[m ^ low] ^ column
            supersets[m] = supersets[m ^ low] & column
        rev = int(f"{m:0{width}b}"[::-1], 2)
        if m <= rev:
            first |= bit
        opposite[min(m, rev)] |= bit
    for m in range(count - 2, -1, -1):
        opposite[m] |= opposite[m + 1]
    return by_size, odd_dot, supersets, first, opposite


@lru_cache(None)
def projection_plan(w, h):
    order = tuple(sorted(range(h + 1), key=lambda y: (min(y, h - y), y)))
    stages = [[] for _ in order]
    for dy in range(1, h + 1):
        # Later rows have no possible partner in this direction.
        last = max(i for i, y in enumerate(order) if y >= dy or y + dy <= h)
        for dx in sorted(range(-w, w + 1), key=abs):
            if gcd(dx, dy) != 1:
                continue
            # Within y % dy, x - dx*(y//dy) identifies a parallel line.
            # Disjoint bit ranges for the residues let OR count occupied lines.
            q = h // dy
            stride = w + 1 + abs(dx) * q
            shifts = tuple(
                (y % dy) * stride + max(dx, 0) * q - (y // dy) * dx
                for y in order[:last + 1]
            )
            stages[last].append(shifts)
    return order, stages


def has_generating_triangle(points):
    n = len(points)
    edge = [[0] * n for _ in points]
    colors = {}
    for i, j in combinations(range(n), 2):
        dx = points[j][0] - points[i][0]
        dy = points[j][1] - points[i][1]
        g = gcd(dx, dy)
        if dy < 0 or (dy == 0 and dx < 0):
            g = -g
        key = (dx // g, dy // g)
        edge[i][j] = edge[j][i] = colors.setdefault(key, 1 << len(colors))

    for i, j, k in combinations(range(n), 3):
        check_time()
        if edge[i][j] == edge[i][k]:
            continue
        reached = [i, j, k]
        outside = set(range(n)).difference(reached)
        active = edge[i][j] | edge[i][k] | edge[j][k]
        while outside:
            new = [v for v in outside if any(edge[v][u] & active for u in reached)]
            if not new:
                break
            for v in new:
                for u in reached:
                    active |= edge[v][u]
                reached.append(v)
                outside.remove(v)
        if not outside:
            return True
    return False


def search_box(w, h, k, path, generated):
    width, height = w + 1, h + 1
    full = (1 << width) - 1
    sides = 1 | (1 << w)
    capacity = width - width % 2
    by_size, odd_dot, supersets, first, opposite = row_tables(width)
    order, stages = projection_plan(w, h)

    @lru_cache(None)
    def size_domain(d, left, row_parity):
        domain = 0
        for s in range(int(d < 2), min(capacity, left) + 1):
            rest = left - s
            lo = (rest + capacity - 1) // capacity
            needed_parity = row_parity ^ int(s != 0)
            lo += (lo ^ needed_parity) & 1
            if lo <= min(height - d - 1, rest):
                domain |= by_size[s]
        return domain

    def visit(left, row_parity, columns, checks):
        check_time()
        d = len(path)
        if d == height:
            points = [(x, y) for m, y in zip(path, order)
                      for x in range(width) if (m >> x) & 1]
            if not has_generating_triangle(points):
                return points
            generated[0] += 1
            return None

        domain = size_domain(d, left, row_parity)
        if d == 0:
            domain &= first
        elif d == 1:
            # Reflections allow row 0 to be the least of the four end masks.
            domain &= opposite[path[0]]
        if width & 1:
            domain &= ~supersets[full ^ columns]
        if d == height - 1:
            domain &= supersets[sides & ~columns]

        if checks and domain:
            previous = path[-1]
            used = k - left
            for base, previous_shift, shift in checks:
                occupied = base | (previous << previous_shift)
                hit = (occupied >> shift) & full
                # With even final size, occupied-line parity is collision
                # parity: each point after the first on a line is a collision.
                # This row adds one collision per selected bit in hit.
                if (used - pop(occupied)) & 1:
                    domain &= odd_dot[hit]
                else:
                    domain &= ~odd_dot[hit]
                if not domain:
                    return None
        if not domain:
            return None

        next_checks = []
        if d + 1 < height:
            for shifts in stages[d + 1]:
                base = 0
                for m, shift in zip(path, shifts):
                    base |= m << shift
                next_checks.append((base, shifts[d], shifts[d + 1]))

        while domain:
            bit = domain & -domain
            domain ^= bit
            m = bit.bit_length() - 1
            path.append(m)
            result = visit(left - pop(m), row_parity ^ int(m != 0),
                           columns | m, next_checks)
            if result is not None:
                return result
            path.pop()
        return None

    return visit(k, 0, 0, ())


def independently_refutes(points):
    # No row masks, primitive-direction labels, or edge colors from the search.
    a = set(points)
    if not a or len(a) != len(points) or len(a) % 2:
        return False

    # Every direction not represented by a pair has exactly len(a) lines.
    for (px, py), (qx, qy) in combinations(a, 2):
        check_time(VERIFY_END)
        dx, dy = qx - px, qy - py
        if len({x * dy - y * dx for x, y in a}) % 2:
            return False

    for p, q, r in combinations(a, 3):
        if (q[0] - p[0]) * (r[1] - p[1]) == (q[1] - p[1]) * (r[0] - p[0]):
            continue
        u = {p, q, r}
        while u != a:
            check_time(VERIFY_END)
            enlarged = u.copy()
            for (px, py), (qx, qy) in combinations(u, 2):
                dx, dy = qx - px, qy - py
                lines = {x * dy - y * dx for x, y in u}
                for x, y in a - u:
                    if x * dy - y * dx in lines:
                        enlarged.add((x, y))
            if enlarged == u:
                break
            u = enlarged
        if u == a:
            return False
    return True


def main():
    done = {}
    current = None
    path = []
    generated = [0]
    verifying = False
    witness = None
    status = "none_found"
    try:
        # Exact spans avoid repeating smaller boxes inside each of b=4,...,9.
        # Zero spans cannot work: the containing line is alone in its direction.
        jobs = sorted((job_cost(w, h, k), h, w, k)
                      for h in range(1, 10) for w in range(1, h + 1)
                      for k in range(8, 19, 2))
        for cost, h, w, k in jobs:
            current = (w, h, k)
            path.clear()
            check_time()
            points = search_box(w, h, k, path, generated) if cost else None
            if points is not None:
                verifying = True
                if not independently_refutes(points):
                    raise ArithmeticError("independent verification rejected the candidate")
                witness = sorted(points)
                status = "counterexample"
                note = "Direct determinant checks confirmed all-evenness and failure of closure from every noncollinear triple."
                break
            done.setdefault((w, h), []).append(k)
            current = None
        else:
            note = f"The grid search finished with generating triangles for all {generated[0]} all-even representatives encountered."
    except Deadline:
        if verifying:
            status = "error"
            note = "Independent verification did not finish before its deadline."
        else:
            note = f"The time cutoff stopped the search after generating triangles were found for {generated[0]} all-even representatives."
    except Exception as exc:
        status = "error"
        note = f"The search failed with {type(exc).__name__}: {exc}."

    checked = "Completed exact coordinate spans up to translation and axis exchange (w x h: sizes): "
    checked += "; ".join(f"{w}x{h}:" + ",".join(map(str, sorted(sizes)))
                         for (w, h), sizes in sorted(done.items())) or "none"
    if current is not None:
        w, h, k = current
        checked += (f"; in {w}x{h} at size {k}, representative row-mask vectors "
                    f"lexicographically before prefix {path} (short prefix sorts first; "
                    "rows 0,h,1,h-1,... without repeats, bit x for column x, row 0 "
                    "least among both end masks and their width-bit reversals)")
        if witness is not None:
            checked += ", plus the witness itself"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
