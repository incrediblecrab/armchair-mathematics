```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import gcd

FIRST, LAST = 11, 25
SEARCH_END = START + 850
VERIFY_END = START + 880


class Deadline(Exception):
    pass


class VerificationError(Exception):
    pass


def tick(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def ring_rows(n):
    # Representatives: b > 0, plus (1,0). Reversing any generator
    # translates the zonotope by an integer vector, preserving all counts.
    edges = [(n, 0)]
    xmin, xmax, top = 0, n, 0
    for b in range(1, n + 1):
        tick()
        for a in range(-n, n + 1):
            tick()
            if gcd(abs(a), b) != 1:
                continue
            k = n // max(abs(a), b)
            dx, dy = k * a, k * b
            edges.append((dx, dy))
            xmin += min(0, dx)
            xmax += max(0, dx)
            top += dy

    # Every polygon edge is perpendicular to a supporting normal that
    # vanishes on some generator: otherwise the exposed face is a point.
    # The horizontal generator supplies the separate strip 0 <= y <= top.
    strips = []
    for a, b in edges:
        tick()
        if b == 0:
            continue
        low = high = 0
        for dx, dy in edges:
            tick()
            dot = b * dx - a * dy
            if dot < 0:
                low += dot
            else:
                high += dot
        strips.append((a, b, low, high))

    hull = []
    for y in range(top + 1):
        tick()
        left, right = xmin, xmax
        for a, b, low, high in strips:
            tick()
            ay = a * y
            left = max(left, (low + ay + b - 1) // b)
            right = min(right, (high + ay) // b)
        hull.append((left, right))

    # Strict reading: both H_n and the real square are closed. Touching a
    # support line is not a violation. By convexity all four corners being
    # in H_n is necessary and sufficient for containment of the whole square.
    r = n + 1
    rows = []
    for y, (left, right) in enumerate(hull):
        tick()
        if left > right:
            rows.append(())
            continue
        if y < r or y + r > top:
            rows.append(((left, right),))
            continue
        l0, u0 = hull[y - r]
        l1, u1 = hull[y + r]
        inner_l = max(left, max(l0, l1) + r)
        inner_u = min(right, min(u0, u1) - r)
        if inner_l > inner_u:
            rows.append(((left, right),))
            continue
        runs = []
        if left < inner_l:
            runs.append((left, inner_l - 1))
        if inner_u < right:
            runs.append((inner_u + 1, right))
        rows.append(tuple(runs))
    return rows


def band_prefix(rows, y, n):
    # Column heights in this vertical band change only at run endpoints.
    # A change d at k contributes (t+1-k)*d to the prefix through t >= k.
    changes = {}
    for j in range(max(0, y - n), min(len(rows), y + n + 1)):
        tick()
        for left, right in rows[j]:  # At most two runs.
            changes[left] = changes.get(left, 0) + 1
            stop = right + 1
            changes[stop] = changes.get(stop, 0) - 1

    keys = sorted(changes)
    mass, moment = [0], [0]
    for k in keys:
        tick()
        d = changes[k]
        mass.append(mass[-1] + d)
        moment.append(moment[-1] + k * d)

    def prefix(t):
        i = bisect_right(keys, t)
        return (t + 1) * mass[i] - moment[i]

    return prefix


def direct_count(n, px, py):
    # Independent primal membership test using the real t_d in the
    # definition, without the search's support inequalities or lattice runs.
    if n < 1:
        raise VerificationError("The candidate is outside the domain.")
    pieces = []
    height = 0
    for a in range(-n, n + 1):
        tick(VERIFY_END)
        for b in range(1, n + 1):
            tick(VERIFY_END)
            if gcd(abs(a), b) == 1:
                k = n // max(abs(a), b)
                pieces.append((a, b, k))
                height += b * k
    pieces.sort(key=lambda d: Fraction(d[0], d[1]))

    # At fixed y, each positive-b segment supplies between 0 and k*b
    # units of height at x-cost a/b per unit. Moving height to a cheaper
    # segment minimizes x; reversing the order maximizes it. Convexity
    # makes every intermediate x attainable.
    def fill(y, ordered):
        x = 0
        for a, b, k in ordered:
            tick(VERIFY_END)
            if y <= b * k:
                return Fraction(x * b + a * y, b)
            x += a * k
            y -= b * k
        raise VerificationError("The independent height allocation failed.")

    @lru_cache(maxsize=4 * n + 3)
    def span(y):
        if not 0 <= y <= height:
            return None
        # The remaining generator (1,0) independently adds any x in [0,n].
        return fill(y, pieces), n + fill(y, reversed(pieces))

    def inside(x, y):
        bounds = span(y)
        return bounds is not None and bounds[0] <= x <= bounds[1]

    r = n + 1

    def retained(x, y):
        return inside(x, y) and not (
            inside(x - r, y - r) and inside(x + r, y - r)
            and inside(x - r, y + r) and inside(x + r, y + r)
        )

    if not retained(px, py):
        raise VerificationError("Independent verification rejected the centre.")
    count = 0
    for y in range(py - n, py + n + 1):
        tick(VERIFY_END)
        for x in range(px - n, px + n + 1):
            tick(VERIFY_END)
            if retained(x, y):
                count += 1
    return count


def search():
    done = FIRST - 1
    active = last = None
    verifying = False

    def result(status, note, witness=None):
        checked = (f"All retained centres for every integer {FIRST} <= n <= {done}"
                   if done >= FIRST else "No complete n")
        if active is not None:
            checked += f"; n={active}: "
            if last is None:
                checked += "no centres tested"
            else:
                x, y = last
                checked += (f"all retained centres through (y,x)=({y},{x}) "
                            "inclusive in lexicographic order, using b>0 plus (1,0)")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for n in range(FIRST, LAST + 1):
            active, last = n, None
            tick()
            rows = ring_rows(n)
            need = 2 * n * n + 2 * n + 1
            for y, runs in enumerate(rows):
                tick()
                if not runs:
                    continue
                prefix = band_prefix(rows, y, n)
                for left, right in runs:
                    for x in range(left, right + 1):
                        tick()
                        count = prefix(x + n) - prefix(x - n - 1)
                        last = (x, y)
                        if count >= need:
                            continue
                        verifying = True
                        actual = direct_count(n, x, y)
                        if actual != count or actual >= need:
                            raise VerificationError(
                                "Independent enumeration did not confirm the deficient count."
                            )
                        return result(
                            "counterexample",
                            "Direct enumeration independently confirmed the deficient count.",
                            {"n": n, "representatives": "b > 0 or (a,b) = (1,0)",
                             "p": [x, y], "count": actual},
                        )
            done, active = n, None
    except Deadline:
        if verifying:
            return result("error", "The deadline expired before independent verification finished.")
        return result("none_found", "The search reached its time cutoff without a deficient centre.")
    except VerificationError as exc:
        return result("error", str(exc))
    except MemoryError:
        return result("error", "A memory allocation failed.")

    return result("none_found", "Every retained centre in the searched range met the bound.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
