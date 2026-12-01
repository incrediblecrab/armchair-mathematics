```python
import time

START = time.monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 888

import json
from functools import lru_cache
from itertools import combinations
from math import comb, gcd

popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


class Found(Exception):
    pass


def check(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def low_index(mask):
    return (mask & -mask).bit_length() - 1


def cell_key(x, y, w, h):
    a, b = min(x, w - x), min(y, h - y)
    return min(a, b), max(a, b), x, y


@lru_cache(maxsize=4)
def geometry(w, h):
    # Assign corners and outer layers first to expose long-direction constraints.
    cells = [(x, y) for x in range(w + 1) for y in range(h + 1)]
    cells.sort(key=lambda p: cell_key(*p, w, h), reverse=True)
    m = len(cells)
    columns, rows = [0] * (w + 1), [0] * (h + 1)
    pencils = {}

    for i, (x, y) in enumerate(cells):
        check()
        bit = 1 << i
        columns[x] |= bit
        rows[y] |= bit
        for j in range(i):
            check()
            u, v = cells[j]
            dx, dy = x - u, y - v
            g = gcd(dx, dy)
            dx, dy = dx // g, dy // g
            if dx < 0 or (dx == 0 and dy < 0):
                dx, dy = -dx, -dy
            lines = pencils.setdefault((dx, dy), {})
            offset = dx * y - dy * x
            lines[offset] = lines.get(offset, 0) | bit | (1 << j)

    # One or three occupied horizontal levels already fail horizontally.
    # With exactly two, the pair from the leftmost lower point to the
    # rightmost upper point uniquely maximizes dx among upward pairs.
    # Its direction has n-1 occupied lines, odd for even n. Likewise for
    # columns. Thus at least four levels on each axis are necessary.
    required = (columns if w == 3 else [columns[0], columns[-1]]) + (
        rows if h == 3 else [rows[0], rows[-1]]
    )
    bounds_at = [[] for _ in range(m + 1)]
    for line in required:
        bounds_at[low_index(line)].append(line)

    families = []
    equations_at = [[] for _ in range(m + 1)]
    for lines in pencils.values():
        check()
        family = tuple(lines.values())
        families.append(family)
        # When only bits [0,k) remain undecided, each line of this
        # direction has at most one undecided cell. Take the earliest
        # such stage: k is the smallest second-lowest index on any line.
        k = min(low_index(line & (line - 1)) for line in family)
        free = (1 << k) - 1
        equations_at[k].append(tuple((line, line & free) for line in family))

    return cells, families, equations_at, bounds_at


def has_contagious_triangle(mask, cells, families):
    points = [(1 << i, x, y) for i, (x, y) in enumerate(cells)
              if mask & (1 << i)]
    directions = []
    for family in families:
        check()
        lines = []
        for line in family:
            hit = mask & line
            if hit & (hit - 1):
                lines.append(hit)
        if lines:
            directions.append(lines)

    for (a, x, y), (b, u, v), (c, z, t) in combinations(points, 3):
        check()
        if (u - x) * (t - y) == (v - y) * (z - x):
            continue
        current = a | b | c
        while current != mask:
            check()
            following = current
            for lines in directions:
                check()
                active = False
                reachable = 0
                for line in lines:
                    hit = current & line
                    if hit:
                        reachable |= line
                        if hit & (hit - 1):
                            active = True
                if active:
                    following |= reachable
            if following == current:
                break
            # Every addition in this batch was legal before the batch.
            current = following
        if current == mask:
            return True
    return False


def verify_from_definition(points, w, h, n):
    # Independent of the search's line masks, parity equations and batch closure.
    check(VERIFY_END)
    if not points or len(points) != n or len(set(points)) != n or n % 2:
        return False
    if any(type(x) is not int or type(y) is not int for x, y in points):
        return False
    xs, ys = zip(*points)
    if (min(xs), max(xs), min(ys), max(ys)) != (0, w, 0, h):
        return False

    # Strict reading: count distinct occupied translates for EVERY nonzero
    # real direction. A non-secant direction gives exactly n translates;
    # every other direction is parallel to one of the pairs below.
    for (x, y), (u, v) in combinations(points, 2):
        check(VERIFY_END)
        dx, dy = u - x, v - y
        offsets = {dx * b - dy * a for a, b in points}
        if len(offsets) % 2:
            return False

    def legal(q, earlier):
        # Only i != j is required; h may equal either one. q is new, so
        # determinant zero allows either sign of scalar but never zero.
        for hx, hy in earlier:
            check(VERIFY_END)
            rx, ry = q[0] - hx, q[1] - hy
            for (ix, iy), (jx, jy) in combinations(earlier, 2):
                check(VERIFY_END)
                if rx * (jy - iy) == ry * (jx - ix):
                    return True
        return False

    for a, b, c in combinations(points, 3):
        check(VERIFY_END)
        if ((b[0] - a[0]) * (c[1] - a[1])
                == (b[1] - a[1]) * (c[0] - a[0])):
            continue
        earlier = [a, b, c]
        while len(earlier) < n:
            check(VERIFY_END)
            for q in points:
                check(VERIFY_END)
                if q not in earlier and legal(q, earlier):
                    earlier.append(q)
                    break
            else:
                # A proper closed superset of this seed traps every order.
                break
        if len(earlier) == n:
            return False
    return True


class Progress:
    def __init__(self):
        self.done = 0
        self.job = None
        self.cut = 0
        self.verifying = False

    def describe(self):
        text = (
            "Even n=8..16 in {0,...,8}^2, translated to zero coordinate "
            "minima and axes swapped to give exact spans w>=h. "
            "Spans h<=2 are impossible. Among jobs (w,h,n) with "
            "3<=h<=w<=8 and n<=(w+1)(h+1), sorted ascending by "
            "(binom((w+1)(h+1),n),w,h,n), the first "
            f"{self.done} jobs are complete."
        )
        if self.job is not None:
            text += (
                f" In the next job {self.job}, all assignment words <{self.cut} "
                "are covered (occupied=1; first cell is the most significant "
                "bit; cells sorted ascending by (min(a,b),max(a,b),x,y), "
                "a=min(x,w-x), b=min(y,h-y))."
            )
        return text


def search_box(w, h, n, progress):
    cells, families, equations_at, bounds_at = geometry(w, h)
    m = len(cells)
    const = 1 << m
    basis = [0] * m
    basis[0] = const - 1  # XOR of all cell bits is zero, since n is even.
    trail = []

    def insert(row, free, ones):
        # GF(2) equation: parity(row & completed_assignment_with_const) = 0.
        # Pivot on the lowest free bit, so later descending decisions can
        # read off a forced value without modifying old rows.
        while row & free:
            check()
            j = low_index(row & free)
            if not basis[j]:
                basis[j] = row
                trail.append(j)
                return True
            row ^= basis[j]
        return (popcount(row & ones) & 1) == 0

    def consistent(k, selected, ones):
        for line in bounds_at[k]:
            if not (line & selected):
                return False
        free = (1 << k) - 1
        for family in equations_at[k]:
            check()
            row = 0
            for line, remaining_bit in family:
                check()
                hit = selected & line
                if hit:
                    # For even n, even line count is equivalent to even
                    # total deficit sum_L max(0, |A intersect L|-1).
                    # With t>0 known hits this line contributes t-1 plus
                    # its remaining bit, if any. With no hits it adds zero.
                    row ^= remaining_bit
                    if (popcount(hit) & 1) == 0:
                        row ^= const
            if row and not insert(row, free, ones):
                return False
        return True

    def visit(k, selected, need):
        progress.cut = selected
        check()
        mark = len(trail)
        ones = selected | const
        if consistent(k, selected, ones):
            if k:
                bit = 1 << (k - 1)
                eq = basis[k - 1]
                forced = (popcount(eq & ones) & 1) if eq else None
                if need < k and forced != 1:
                    visit(k - 1, selected, need)
                if need > 0 and forced != 0:
                    visit(k - 1, selected | bit, need - 1)
            elif not has_contagious_triangle(selected, cells, families):
                points = sorted(p for i, p in enumerate(cells)
                                if selected & (1 << i))
                progress.verifying = True
                if not verify_from_definition(points, w, h, n):
                    raise ArithmeticError("independent verification rejected candidate")
                progress.cut = selected + 1
                raise Found(points)

        progress.cut = selected + (1 << k)
        while len(trail) > mark:
            check()
            basis[trail.pop()] = 0

    visit(m, 0, n)


def main():
    progress = Progress()
    status, witness = "none_found", None
    note = "No counterexample occurs in the completed finite search."
    try:
        # Exact bounding boxes avoid repeats across grid sizes b=4,...,8.
        # The unrestricted subset count is an integer cost estimate only.
        jobs = []
        for w in range(3, 9):
            for h in range(3, w + 1):
                check()
                area = (w + 1) * (h + 1)
                for n in range(8, min(16, area) + 1, 2):
                    jobs.append((comb(area, n), w, h, n))
        for _, w, h, n in sorted(jobs):
            progress.job, progress.cut = (w, h, n), 0
            check()
            search_box(w, h, n, progress)
            progress.done += 1
            progress.job = None
    except Found as result:
        status, witness = "counterexample", result.args[0]
        note = "Independent determinant tests verified all-evenness and failure of every noncollinear seed."
    except Deadline:
        if progress.verifying:
            status = "error"
            note = "Independent verification reached its deadline, so no witness is reported."
        else:
            note = "The search deadline was reached without a counterexample in the covered range."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    print(json.dumps({"status": status, "checked": progress.describe(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
