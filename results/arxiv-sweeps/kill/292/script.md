```python
import time

START = time.monotonic()
DEADLINE = START + 855  # Reserve time for independent verification and cleanup.

import json
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, product
from math import factorial, gcd


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))  # At most five terms.


def scan(m, n, progress):
    # Strict reading: use the undoubled segment [0,k_d] exactly once per pair.
    # Reversing a representative translates both sets of sums by an integer
    # vector, so fixing the first nonzero coordinate positive loses no holes.
    gens = []
    for d in product(range(-n, n + 1), repeat=m):
        tick()
        if d > (0,) * m and reduce(gcd, d, 0) == 1:
            gens.append((d, n // max(map(abs, d))))

    # Normalize each partial bounding box to start at zero. Adding c*d in
    # original coordinates then adds the nonnegative shift c*d - step_low.
    low = [0] * m
    widths = [(0,) * m]
    layers = []
    for d, k in gens:
        tick()
        step_low = tuple(min(0, k * v) for v in d)
        shifts = []
        for c in range(k + 1):
            tick()
            shifts.append(tuple(c * v - b for v, b in zip(d, step_low)))
        layers.append(shifts)
        low = [a + b for a, b in zip(low, step_low)]
        widths.append(tuple(a + k * abs(v) for a, v in zip(widths[-1], d)))

    W = widths[-1][0]
    if widths[-1] != (W,) * m:
        raise ArithmeticError("inconsistent bounding-box widths")
    progress["W"] = W
    mid = (W + 1) // 2

    # For x=p-low, q=2*x-W is centered. This is only a coordinate change:
    # we enumerate integer x, not all integer points of a doubled zonotope.
    # Signed permutations preserve the centered real AND integral sums:
    # a sign change of a generator replaces c by k-c when reorienting it.
    # Thus it suffices to take W >= x[0] >= ... >= x[-1] >= mid.
    #
    # Exact real feasibility: a facet normal is perpendicular to m-1
    # independent generators. Their signed minors give an integer normal
    # with entries bounded by B. By symmetry and the rearrangement inequality,
    # only normals with decreasing nonnegative entries are needed for sorted q.
    # The support bound in q coordinates is sum_d k_d * |a.d|.
    B = factorial(m - 1) * n ** (m - 1)
    inequalities = []
    for asc in combinations_with_replacement(range(B + 1), m):
        tick()
        if reduce(gcd, asc, 0) != 1:
            continue
        a = asc[::-1]
        h = zeros = 0
        for d, k in gens:
            tick()
            v = dot(a, d)
            h += k * abs(v)
            zeros += (v == 0)
        if m == 3 and zeros < 2:
            continue  # Cannot be a facet; all actual facets are retained.
        inequalities.append((a, h))

    # One bitset describes ONE last-coordinate fibre. Compute fibres on
    # demand; neither the bounding-box product nor a subset-sum catalogue
    # is constructed. Eviction changes runtime, never the answer.
    @lru_cache(maxsize=196608)
    def reachable(i, prefix):
        tick()
        if i == 0:
            return int(not any(prefix))
        bits = 0
        prev = widths[i - 1]
        for shift in layers[i - 1]:
            tick()
            child = tuple(v - s for v, s in zip(prefix, shift))
            if all(0 <= v <= b for v, b in zip(child, prev)):
                bits |= reachable(i - 1, child) << shift[-1]
        return bits

    try:
        for prefix in combinations_with_replacement(range(W, mid - 1, -1), m - 1):
            tick()
            q = tuple(2 * v - W for v in prefix)
            top = prefix[-1]
            for a, h in inequalities:
                tick()
                room = h - dot(a[:-1], q)
                if a[-1]:
                    top = min(top, (room + a[-1] * W) // (2 * a[-1]))
                elif room < 0:
                    top = mid - 1
                if top < mid:
                    break

            if top >= mid:
                # The exact real-feasible integer last coordinates are mid..top.
                mask = ((1 << (top - mid + 1)) - 1) << mid
                missing = mask & ~reachable(len(gens), prefix)
                if missing:
                    last = (missing & -missing).bit_length() - 1
                    return tuple(v + b for v, b in zip(prefix + (last,), low))
                progress["classes"] += top - mid + 1
            progress["fibres"] += 1
        return None
    finally:
        reachable.cache_clear()


def det(rows):
    # Used only for independent verification; order is at most three.
    if not rows:
        return 1
    return sum(
        (-1) ** j * v * det([r[:j] + r[j + 1:] for r in rows[1:]])
        for j, v in enumerate(rows[0])
    )


def real_certificate(gens, y):
    """Construct z with sum z*d=y and -k <= z <= k, using exact fractions."""
    tick()
    r = len(y)
    if not any(y):
        return [Fraction(0)] * len(gens), (0,) * r

    # Shoot a ray from the center to the boundary. On a facet hit by the
    # ray, every non-tangent coefficient is forced. Solve for the tangent
    # generators in one lower dimension, then scale back toward the center.
    best = Fraction(0)
    normal = None
    for subset in combinations(gens, r - 1):
        tick()
        rows = [d for d, _ in subset]
        a = tuple(
            (-1) ** j * det([d[:j] + d[j + 1:] for d in rows])
            for j in range(r)
        )
        s = dot(a, y)
        if not s:
            continue
        h = 0
        for d, k in gens:
            tick()
            h += k * abs(dot(a, d))
        ratio = Fraction(abs(s), h)
        if ratio > best:
            best = ratio
            normal = a if s > 0 else tuple(-v for v in a)

    if normal is None or best > 1:
        raise ArithmeticError("independent real-feasibility check failed")

    drop = next(j for j, v in enumerate(normal) if v)
    residual = [Fraction(v) / best for v in y]
    tangent, coeff = [], []
    for d, k in gens:
        tick()
        s = dot(normal, d)
        if s:
            z = k if s > 0 else -k
            coeff.append(z)
            residual = [v - z * w for v, w in zip(residual, d)]
        else:
            coeff.append(None)
            tangent.append((d[:drop] + d[drop + 1:], k))

    # Deleting this coordinate is injective on the tangent hyperplane.
    inner, _ = real_certificate(tangent, residual[:drop] + residual[drop + 1:])
    it = iter(inner)
    for i, z in enumerate(coeff):
        tick()
        coeff[i] = best * (next(it) if z is None else z)
    return coeff, normal


def verify(m, n, p):
    if m < 3 or n < 1 or len(p) != m or not all(type(v) is int for v in p):
        raise ValueError("candidate outside the conjecture's domain")

    # Rebuild the definition, independently of the search's shifts and fibres.
    gens = []
    y = [2 * v for v in p]
    for d in product(range(n, -n - 1, -1), repeat=m):
        tick()
        if next((v for v in d if v), 0) <= 0:
            continue
        if reduce(gcd, map(abs, d), 0) != 1:
            continue
        k = n // max(map(abs, d))
        gens.append((d, k))
        y = [s - k * v for s, v in zip(y, d)]

    coeff, normal = real_certificate(gens, y)
    total = [Fraction(0)] * m
    terms = []
    if len(coeff) != len(gens):
        raise ArithmeticError("incomplete real certificate")
    for (d, k), z in zip(gens, coeff):
        tick()
        t = (Fraction(z) + k) / 2
        if not 0 <= t <= k:
            raise ArithmeticError("real coefficient outside its undoubled bounds")
        total = [s + t * v for s, v in zip(total, d)]
        if t:
            terms.append([d, t.numerator, t.denominator])
    if tuple(total) != p:
        raise ArithmeticError("real certificate does not sum to the candidate")

    # Independent negative check: directly branch on integer coefficients.
    # Prune only when a necessary suffix bound fails. The extra coordinate
    # is an exact linear form, useful for pruning points close to a facet.
    items = []
    for d, k in gens:
        tick()
        items.append((d + (dot(normal, d),), k))
    items.sort(key=lambda item: -abs(item[0][-1]))
    N = len(items)
    lo = [(0,) * (m + 1)] * (N + 1)
    hi = lo.copy()
    for i in range(N - 1, -1, -1):
        tick()
        d, k = items[i]
        lo[i] = tuple(s + min(0, k * v) for s, v in zip(lo[i + 1], d))
        hi[i] = tuple(s + max(0, k * v) for s, v in zip(hi[i + 1], d))

    @lru_cache(maxsize=65536)
    def possible(i, remainder):
        tick()
        if any(not a <= v <= b for a, v, b in zip(lo[i], remainder, hi[i])):
            return False
        if not any(remainder):
            return True
        if i == N:
            return False
        d, k = items[i]
        for c in range(k + 1):
            tick()
            if possible(i + 1, tuple(s - c * v for s, v in zip(remainder, d))):
                return True
        return False

    try:
        if possible(0, p + (dot(normal, p),)):
            raise ArithmeticError("independent search found an integral representation")
    finally:
        possible.cache_clear()

    return {
        "m": m, "n": n, "p": p,
        "representatives": "first nonzero coordinate positive",
        "nonzero_real_terms_as_d_numerator_denominator": terms,
    }


def main():
    global DEADLINE
    # Increasing estimated fibre-DP cost (#generators times projected box
    # size). Fixed dimensions and cutoffs also bound the non-cache storage:
    # at most 289 generators and at most 6545 candidate support inequalities.
    cases = ((3, 1), (3, 2), (4, 1), (3, 3), (3, 4))
    done = []
    active = witness = None
    verifying = False
    status = "none_found"
    note = "No counterexample was found in the completed cases."
    try:
        for m, n in cases:
            tick()
            active = {"m": m, "n": n, "fibres": 0, "classes": 0}
            p = scan(m, n, active)
            if p is not None:
                verifying = True
                DEADLINE = START + 883
                witness = verify(m, n, p)
                status = "counterexample"
                note = "An exact real decomposition was verified and independent bounded integer enumeration excluded every integral decomposition."
                break
            done.append("({},{}): all hull lattice points ({} symmetry classes)".format(
                m, n, active["classes"]))
            active = None
    except TimeUp:
        if verifying:
            status = "error"
            note = "A candidate remained unverified at the time cutoff."
        else:
            note = "The search reached its time cutoff without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = "Computation failed with {}: {}.".format(type(exc).__name__, exc)

    checked = list(done)
    if active is not None:
        part = "({},{}): {} complete canonical prefix fibres".format(
            active["m"], active["n"], active["fibres"])
        if "W" in active:
            W = active["W"]
            mid = (W + 1) // 2
            part += (
                ", the first prefixes in combinations_with_replacement("
                "range({},{},-1),{}), with last x from {} through prefix[-1]; "
                "x_i=p_i-sum_d min(0,k_d*d_i); {} in-hull symmetry classes"
            ).format(W, mid - 1, active["m"] - 1, mid, active["classes"])
        if witness is not None:
            part += "; additionally the reported witness"
        checked.append(part)
    print(json.dumps({"status": status, "checked": "; ".join(checked) or "No cases",
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
