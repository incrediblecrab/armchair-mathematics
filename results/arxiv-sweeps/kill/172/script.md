```python
import time

START = time.monotonic()

import json
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial, isqrt


class SearchDeadline(Exception):
    pass


def check_time(verifying=False):
    # Reserve time for independent verification, then for final JSON output.
    if time.monotonic() >= START + (885 if verifying else 860):
        if verifying:
            raise TimeoutError("independent verification reached its deadline")
        raise SearchDeadline


# Strict reading: X is a nonempty set of distinct points in the closed cube.
# A tour visits each point once and includes the closing edge, even for one
# or two points. Equality is not a refutation. The grids limit only the search.
def point(i):
    return (i // 9, (i // 3) % 3, i % 3)  # Coordinate numerators over 2.


RADS = (1, 2, 3, 5, 6)
UNIT = {r: isqrt(r << 192) for r in RADS}
LIMIT = 64 * UNIT[2]  # Multiply all actual costs by 2^3: 8 * 8*sqrt(2).

# Exact order encoding for this search, not an uncertified rounding test:
# With integer coordinate numerators, a scaled edge costs s*sqrt(s), s <= 12.
# Every compared sum has at most eight edges and is < 336, as is the bound.
# A difference D is an algebraic integer in Q(sqrt(2),sqrt(3),sqrt(5)).
# Each of its eight conjugates has magnitude < 672 < 2^10. If D != 0,
# its nonzero integral norm gives |D| > 2^-70. Replacing each sqrt(r) by
# UNIT[r]/2^96 changes D by < 672/2^96, since the sum of absolute coefficient
# differences is < 672. Thus the integer keys preserve strict comparisons.
# They preserve equality too: RADS gives distinct multiquadratic basis terms.
EDGE_TERM = {  # s: (c, r) such that s*sqrt(s) = c*sqrt(r)
    0: (0, 1), 1: (1, 1), 2: (2, 2), 3: (3, 3), 4: (8, 1),
    5: (5, 5), 6: (6, 6), 8: (16, 2), 9: (27, 1), 12: (24, 3),
}


def edge_key(p, q):
    s = sum((x - y) ** 2 for x, y in zip(p, q))
    c, r = EDGE_TERM[s]
    return c * UNIT[r]


def make_dp(points):
    weights = tuple(tuple(edge_key(p, q) for q in points) for p in points)

    @lru_cache(maxsize=32768)
    def path(mask, end):
        # Start at the least ID in mask, visit the rest of mask, then go to
        # end. Setting end to the start at the top level closes the tour.
        root = mask & -mask
        remaining = mask ^ root
        if not remaining:
            return weights[root.bit_length() - 1][end]
        best = None
        while remaining:
            check_time()
            bit = remaining & -remaining
            remaining ^= bit
            v = bit.bit_length() - 1
            cost = path(mask ^ bit, v) + weights[v][end]
            if best is None or cost < best:
                best = cost
        return best

    return path


def cube_actions(points):
    # Fixed 48-by-27 table of single-point images, independent of tour size.
    actions = []
    for axes in permutations(range(3)):
        for flips in range(8):
            check_time()
            row = []
            for p in points:
                a, b, c = (
                    2 - p[axes[j]] if flips & (1 << j) else p[axes[j]]
                    for j in range(3)
                )
                row.append(1 << (9 * a + 3 * b + c))
            actions.append(tuple(row))
    peak = tuple(max(row[i] for row in actions) for i in range(27))
    return actions, peak


def representative(ids, mask, actions, peak):
    # Keep the largest integer mask in each orbit. If even one point can
    # move above the current highest bit, some image is already larger.
    if any(peak[i] > mask for i in ids):
        return False
    for row in actions:
        check_time()
        image = 0
        for i in ids:
            image |= row[i]
        if image > mask:
            return False
    return True


def direct_compare(a, b):
    # Independent verifier: decide the sign using outward integer enclosures,
    # never using the DP keys. Identical coefficients handle exact ties.
    diff = tuple(x - y for x, y in zip(a, b))
    if not any(diff):
        return 0
    for bits in (8, 16, 32, 64, 128):
        check_time(verifying=True)
        lo = hi = 0
        for c, r in zip(diff, RADS):
            n = r << (2 * bits)
            floor = isqrt(n)
            ceil = floor + (floor * floor != n)
            u, v = c * floor, c * ceil
            lo += min(u, v)
            hi += max(u, v)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
    raise ArithmeticError("the exact radical enclosures did not separate")


def verify(points, dp_min):
    n = len(points)
    if not 1 <= n <= 8 or len(set(points)) != n:
        raise ValueError("candidate is empty, repeated, or outside the search range")
    if any(len(p) != 3 or any(type(x) is not int or not 0 <= x <= 2 for x in p)
           for p in points):
        raise ValueError("candidate coordinates are not half-grid points in the cube")

    best = best_order = None
    count = 0
    # Fixing the first point only removes cyclic rotations. Stream both
    # orientations and recompute every edge directly from the coordinates.
    for tail in permutations(range(1, n)):
        check_time(verifying=True)
        order = (0,) + tail
        coeff = [0] * len(RADS)
        for j, v in enumerate(order):
            p, q = points[order[j - 1]], points[v]
            s = sum((p[h] - q[h]) ** 2 for h in range(3))
            if s:
                t = isqrt(s)
                while s % (t * t):
                    t -= 1
                coeff[RADS.index(s // (t * t))] += s * t
        count += 1
        if best is None or direct_compare(coeff, best) < 0:
            best, best_order = coeff, order

    if count != factorial(n - 1):
        raise ArithmeticError("direct tour enumeration was incomplete")
    bound = tuple(8 * 2**3 if r == 2 else 0 for r in RADS)
    if direct_compare(best, bound) <= 0:
        raise ArithmeticError("direct enumeration found a tour at or below the bound")
    if sum(c * UNIT[r] for c, r in zip(best, RADS)) != dp_min:
        raise ArithmeticError("the independently computed minima disagree")

    return {
        "point_numerators": points,
        "coordinate_denominator": 2,
        "minimizing_order_zero_based": best_order,
        "minimum": {
            "numerator_terms_c_times_sqrt_r": [
                [c, r] for c, r in zip(best, RADS) if c
            ],
            "denominator": 8,
        },
        "orders_verified_with_first_point_fixed": count,
    }


def search(ledger):
    points = tuple(point(i) for i in range(27))
    corners = tuple(i for i, p in enumerate(points) if 1 not in p)
    path = make_dp(points)
    actions, peak = cube_actions(points)

    for phase, universe, sizes in (
        (0, corners, range(1, 9)),
        (1, range(27), range(3, 9)),
    ):
        for k in sizes:
            row = [k, 0, 0]
            ledger[phase].append(row)
            for ids in combinations(universe, k):
                check_time()
                mask = sum(1 << i for i in ids)
                if phase == 1 and not representative(ids, mask, actions, peak):
                    row[1] += 1
                    continue
                optimum = path(mask, ids[0])
                if ids == (0, 8, 20, 24) and optimum != LIMIT:
                    raise ArithmeticError("the stated tetrahedron failed its equality check")
                witness = None
                if optimum > LIMIT:
                    witness = verify(tuple(points[i] for i in ids), optimum)
                row[1] += 1
                row[2] += 1
                if witness is not None:
                    return witness
    return None


def main():
    ledger = [[], []]
    witness = None
    try:
        witness = search(ledger)
        if witness is None:
            status = "none_found"
            note = "Every tested minimum was at most the bound; the finite grids do not settle the conjecture."
        else:
            status = "counterexample"
            note = "Direct enumeration confirmed that the displayed minimum strictly exceeds 2^(7/2)."
    except SearchDeadline:
        status = "none_found"
        note = "The search reached its time budget without a counterexample in the completed range."
    except Exception as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        "ID 9a+3b+c denotes (a,b,c)/2. Each row [k,p,r] covers the first p "
        "increasing k-tuples of IDs in lexicographic order in that phase, "
        "with r minima evaluated. Corner phase (digits 0,2; every tuple): "
        f"{ledger[0]}. Half-grid phase (digits 0,1,2; evaluate exactly the "
        "tuples maximizing sum(2^ID) in their full cube-isometry orbit): "
        f"{ledger[1]}."
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
