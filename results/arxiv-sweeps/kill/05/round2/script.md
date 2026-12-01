```python
#!/usr/bin/env python3
"""
Search tetrahedrally symmetric subsets of the integer simplex sum(p_i) = q.

The fourth coordinate is determined by the first three. Project those three
by P_t(x,y,z) = (x+t*z, y+t*t*z). For two source differences, the planar
parallelism determinant is a polynomial in t of degree at most two. Its
three coefficients are the three signed 2x2 minors of the source differences,
each of absolute value <= 2*q*q. For integer t > 2*q*q, reduction modulo t,
repeated after division by t, shows that the determinant vanishes iff all
three minors vanish. P_t is also injective since each coordinate span is <= q.

Thus no new parallelisms occur, and every occupied-line count is preserved
for the corresponding pair direction. Every other direction has |A| lines.
Moreover, a legal addition stays in the SOURCE affine span of the seed:
its displacement lifts to a multiple of an already generated difference.
Consequently a source set of affine dimension three traps every triple,
even though its image is an actual subset of Z^2.

Search variables select whole orbits of even coordinate permutations. For a
direction, an occupied line is the OR of the variables of the orbits meeting
it. XOR over the lines gives its count modulo two. Python integer bitsets
evaluate these constraints on all subsets of a window simultaneously.
"""

import time

START = time.monotonic()

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd


class Deadline(Exception):
    pass


class CheckFailed(Exception):
    pass


deadline = START + 815


def tick():
    if time.monotonic() >= deadline:
        raise Deadline


def watched(items):
    for i, item in enumerate(items):
        if i % 64 == 0:
            tick()
        yield item


EVEN = tuple(
    p for p in permutations(range(4))
    if sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2 == 0
)


def orbit(a):
    return sorted({(a[i], a[j], a[k], a[l]) for i, j, k, l in EVEN})


def labels(q):
    result = []
    for a in watched(range(q // 4 + 1)):
        for b in watched(range(a, (q - a) // 3 + 1)):
            for c in watched(range(b, (q - a - b) // 2 + 1)):
                d = q - a - b - c
                result.append((a, b, c, d))
                # An S4 orbit splits into two A4 orbits exactly in this case.
                if a < b < c < d:
                    result.append((a, b, d, c))
    return result


@lru_cache(maxsize=32768)
def direction(a, b, c, d):
    g = gcd(gcd(a, b), gcd(c, d))
    v = (a // g, b // g, c // g, d // g)
    w = tuple(-x for x in v)
    return min((u[i], u[j], u[k], u[l])
               for u in (v, w) for i, j, k, l in EVEN)


@lru_cache(maxsize=16)
def truth_tables(k):
    # Bit m of column i is variable i in assignment m.
    ones = (1 << (1 << k)) - 1
    cols = []
    for i in range(k):
        run = 1 << i
        cols.append((ones // ((1 << run) + 1)) << run)
    return ones, cols


def solutions(reps):
    orbs = [orbit(p) for p in reps]
    ones, cols = truth_tables(len(reps))
    odd_size = 0
    tagged = []
    for i, points in enumerate(orbs):
        if len(points) % 2:
            odd_size ^= cols[i]
        tagged.extend((x, y, z, 1 << i) for x, y, z, _ in points)
    live = ones & ~odd_size & ~1  # Generic direction; exclude empty assignment.

    dirs = set()
    for i, (a, b, c, d) in enumerate(reps):
        tick()
        # By equivariance, the first point may be fixed at its orbit label.
        for points in orbs[i:]:
            for x, y, z, w in points:
                if (a, b, c, d) != (x, y, z, w):
                    dirs.add(direction(x - a, y - b, z - c, w - d))

    for u, v, w, _ in watched(sorted(dirs)):
        tick()
        # u < 0: the direction sums to zero, and A4 is transitive on slots.
        lines = {}
        for x, y, z, bit in watched(tagged):
            key = (u * y - v * x, u * z - w * x)
            lines[key] = lines.get(key, 0) | bit

        odd = set()
        for mask in watched(lines.values()):
            if mask in odd:
                odd.remove(mask)
            else:
                odd.add(mask)
        bad = 0
        for mask in watched(odd):
            hit = 0
            while mask:
                bit = mask & -mask
                hit |= cols[bit.bit_length() - 1]
                mask ^= bit
            bad ^= hit
        live &= ~bad
        if not live:
            break
    return live


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1],
            a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])


def audit(q, selected):
    """Independent check on the explicit planar object; no symmetry reduction."""
    source = sorted({p[:3] for rep in selected for p in orbit(rep)})
    t = 2*q*q + 1
    xy = [(x + t*z, y + t*t*z) for x, y, z in source]
    if len(set(xy)) != len(source):
        raise CheckFailed("Projection identified two distinct points")
    if not xy or len(xy) % 2:
        return None

    lifts = {}
    for i, j in watched(combinations(range(len(xy)), 2)):
        dx = xy[j][0] - xy[i][0]
        dy = xy[j][1] - xy[i][1]
        slope = Fraction(dy, dx) if dx else None
        delta = tuple(source[j][k] - source[i][k] for k in range(3))
        previous = lifts.setdefault(slope, delta)
        if cross(delta, previous) != (0, 0, 0):
            raise CheckFailed("A planar direction admitted nonparallel lifts")

    for slope in watched(lifts):
        a, b = (0, 1) if slope is None else (slope.denominator, slope.numerator)
        if len({a*y - b*x for x, y in watched(xy)}) % 2:
            return None

    # Verify a proper trap for EVERY seed without replaying identical closures.
    # The pair check above verifies directly that every legal y-x lies in the
    # lifted seed plane if the current points do. Rank three makes it proper.
    base = source[0]
    ds = [tuple(p[k] - base[k] for k in range(3)) for p in watched(source[1:])]
    normal = next((n for d in watched(ds)
                   for n in (cross(ds[0], d),) if n != (0, 0, 0)), None)
    if normal is None or not any(sum(a*b for a, b in zip(normal, d))
                                 for d in watched(ds)):
        raise CheckFailed("The alleged trap did not have a rank-three source")
    return xy


def windows():
    for q in watched(range(1, 97)):
        r = labels(q)
        n = len(r)
        k = min(16, n)
        spread = [r[i*(n-1)//(k-1)] for i in range(k)] if k > 1 else r
        for name, window in (("first", r[:k]), ("spread", spread), ("last", r[-k:])):
            yield ("survey", q, name), window

    for q in watched(range(1, 97)):
        r = labels(q)
        if len(r) <= 16:
            continue
        chunks = [r[i:i+5] for i in watched(range(0, len(r), 5))]
        for ids in watched(combinations(range(len(chunks)), 3)):
            yield ("chunks", q, ids), [p for i in ids for p in chunks[i]]


def main():
    global deadline
    done = 0
    last = None
    witness = None
    status = "none_found"
    note = "No counterexample occurred in the completed windows."
    verifying = False
    try:
        for label, reps in windows():
            tick()
            q = label[1]
            live = solutions(reps)
            if q <= 4 and label[2] == "first":
                for m in watched(range(1 << len(reps))):
                    chosen = [p for i, p in enumerate(reps) if m & (1 << i)]
                    if (audit(q, chosen) is not None) != bool((live >> m) & 1):
                        raise CheckFailed("Small-simplex direct count disagreed")

            done += 1
            last = label
            if live:
                verifying = True
                deadline = START + 880
                m = (live & -live).bit_length() - 1
                selected = [p for i, p in enumerate(reps) if m & (1 << i)]
                xy = audit(q, selected)
                if xy is None:
                    raise CheckFailed("Explicit witness failed the line-count audit")
                witness = {"points": xy, "q": q, "t": 2*q*q + 1,
                           "orbit_representatives": selected}
                status = "counterexample"
                note = "Every line count is even and every legal addition stays in the proper lifted affine span of its seed."
                break
    except Deadline:
        if verifying:
            status = "error"
            note = "A candidate was found but its independent verification timed out."
        else:
            note = "The search deadline was reached; only fully evaluated windows are counted."
    except (CheckFailed, ArithmeticError, MemoryError) as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        "All nonempty unions within each of the first "
        f"{done} windows (last={json.dumps(last)}) for P_t(x,y,z)="
        "(x+t*z,y+t*t*z), simultaneously for every integer t>2*q^2. "
        "Labels are sorted partitions a<=b<=c<=d of q into four nonnegative "
        "parts in lexicographic order, inserting (a,b,d,c) immediately after "
        "each strictly increasing partition; each label denotes its even "
        "coordinate permutations with the fourth coordinate dropped. "
        "Survey: q=1..96 ascending, n labels, k=min(16,n), windows first k, "
        "indices floor(i*(n-1)/(k-1)) for 0<=i<k (index 0 if k=1), last k, "
        "in that order including repeats. Then q=1..96 ascending with n>16, "
        "consecutive chunks of five labels (last possibly short), windows all "
        "unions of three distinct chunks in lexicographic zero-based index order."
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
