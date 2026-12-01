```python
import time

START = time.monotonic()
SEARCH_END = START + 870
VERIFY_END = START + 885

import json
from collections import OrderedDict
from fractions import Fraction

# Certified integer optima, not merely lengths of known constructions.
GZ = {
    14: 127, 15: 151, 16: 177, 17: 199, 18: 216,
    19: 246, 20: 283, 21: 333, 22: 356, 23: 372,
    24: 425, 25: 480, 26: 492, 27: 553, 28: 585,
}

# Proven real optima through 10 and independently checked ones for 11, 12.
# The unverified claim for 13 is not used, even as a pruning bound.
SMALL = {2: 1, 3: 3, 4: 6, 5: 11, 6: 17, 7: 25,
         8: 34, 9: 44, 10: 55, 11: 72, 12: 85}


class Deadline(Exception):
    pass


def tick(end):
    if time.monotonic() >= end:
        raise Deadline("wall-time budget expired")


def root(n, end):
    # A row (a,b,c,d,h) means (x[a]-x[b]) - (x[c]-x[d]) >= h.
    # Indices in the implementation are zero-based, with x[0] fixed to 0.
    rows = [(i, i - 1, 0, 0, 1) for i in range(1, n)]
    for size in range(3, 13):
        tick(end)
        for i in range(n - size + 1):
            rows.append((i + size - 1, i, 0, 0, SMALL[size]))

    # Reflection preserves length and all indexed-distance conditions.
    # The two end gaps are differently indexed here, so one exceeds the
    # other by at least 1. Keep the orientation with the larger last gap.
    rows.append((n - 1, n - 2, 1, 0, 1))

    # Initially the independent slack variables z[1:] are adjacent gaps
    # minus 1. In general x[i] = (X[i][0] + sum X[i][j]*z[j]) / den.
    X = [[i] + [int(j <= i) for j in range(1, n)] for i in range(n)]
    labels = [-1] + list(range(n - 1))
    return rows, (1, X, labels)


def minimize(rows, basis, limit, end):
    """Exact dual simplex; None certifies infeasibility or length >= limit."""
    den, X, labels = basis
    while True:
        tick(end)
        cost = X[-1]
        # Dual feasibility: cost[1:] >= 0, and every feasible point has
        # nonnegative basis slacks. This bound holds even before LP optimality.
        if cost[0] >= limit * den:
            return None

        # Bland's rule, with row insertion indices as permanent variable
        # labels within this LP. Only the violated row needs a full expansion.
        for rid, (a, b, c, d, h) in enumerate(rows):
            tick(end)
            if X[a][0] - X[b][0] - X[c][0] + X[d][0] < h * den:
                break
        else:
            return den, X, labels

        w = [u - v - s + t for u, v, s, t in zip(X[a], X[b], X[c], X[d])]
        w[0] -= h * den
        k = 0
        for j in range(1, len(w)):
            if w[j] <= 0:
                continue
            if not k:
                k = j
            else:
                cmp = cost[j] * w[k] - cost[k] * w[j]
                if cmp < 0 or (cmp == 0 and labels[j] < labels[k]):
                    k = j
        if not k:
            # This violated slack cannot increase as any basis slack increases.
            return None

        # Replace z[k] by the violated row's slack. den is the positive
        # determinant of the active row basis; w[k] is the new determinant.
        # The adjugate update therefore has exact integer divisions.
        p = w[k]
        new_X = []
        for old in X:
            tick(end)
            coeff = old[k]
            new = [(p * u - coeff * v) // den for u, v in zip(old, w)]
            new[k] = coeff
            new_X.append(new)
        labels = labels[:]
        labels[k] = rid
        den, X = p, new_X


def separation_branch(den, X, end):
    # No grid restriction: inspect an optimum of the continuous rational LP.
    ds = []
    for j in range(1, len(X)):
        tick(end)
        for i in range(j):
            ds.append((X[j][0] - X[i][0], i, j))
    ds.sort()
    if ds[0][0] < den:
        raise ArithmeticError("LP violated the minimum distance")

    # Choose the worst adjacent violation, breaking ties in sorted order.
    # Every actual ruler satisfies one of the two resulting closed halfspaces.
    smallest = den
    branch = None
    for k in range(1, len(ds)):
        tick(end)
        v, i, j = ds[k]
        u, a, b = ds[k - 1]
        gap = v - u
        if gap < smallest:
            smallest = gap
            branch = (j, i, b, a, 1)
            if gap == 0:
                break
    return branch


def search(n, stat, end):
    rows, initial = root(n, end)
    basis = initial
    pending = []
    cache = OrderedDict()

    # Each split settles a previously unsettled pair of indexed distances.
    # Thus path and pending-sibling storage are O(n^4), not the tree size.
    # Retain only 32 warm starts; a cache miss solves from the gap basis.
    while True:
        tick(end)
        basis = minimize(rows, basis, GZ[n], end)
        if basis is not None:
            den, X, _ = basis
            first = separation_branch(den, X, end)
            if first is None:
                return {
                    "n": n,
                    "mark_numerators": [r[0] for r in X],
                    "common_denominator": den,
                    "integer_optimum": GZ[n],
                }

            a, b, c, d, h = first
            prefix = len(rows)
            pending.append((prefix, (c, d, a, b, h)))
            cache[prefix] = basis
            if len(cache) > 32:
                cache.popitem(last=False)
            rows.append(first)
            stat["nodes"] += 1
            continue

        stat["nodes"] += 1
        stat["closed"] += 1
        if not pending:
            stat["exhausted"] = True
            return None
        prefix, sibling = pending.pop()
        del rows[prefix:]
        rows.append(sibling)
        basis = cache.pop(prefix, initial)


def verify(w, end):
    # Independent definition-level check on the serialized witness fields.
    # Strict reading: equality at separation 1 is allowed, equality at G_Z
    # is not a refutation, and pairs sharing a mark are not exempt.
    tick(end)
    n = w["n"]
    den = w["common_denominator"]
    nums = w["mark_numerators"]
    if n < 2 or n not in GZ or w["integer_optimum"] != GZ[n]:
        raise ArithmeticError("invalid integer comparison")
    if len(nums) != n or type(den) is not int or den <= 0:
        raise ArithmeticError("invalid witness representation")
    marks = [Fraction(v, den) for v in nums]
    if marks[0] != 0 or not marks[-1] < GZ[n]:
        raise ArithmeticError("witness has invalid origin or is not shorter")

    previous = []
    for j in range(1, n):
        tick(end)
        if marks[j] <= marks[j - 1]:
            raise ArithmeticError("marks are not strictly increasing")
        for i in range(j):
            tick(end)
            delta = marks[j] - marks[i]
            if delta < 1:
                raise ArithmeticError("indexed distance is below one")
            for other in previous:
                tick(end)
                if abs(delta - other) < 1:
                    raise ArithmeticError("two indexed distances are too close")
            previous.append(delta)


def main():
    stats = {}
    status = "none_found"
    witness = None
    note = "No strict improvement was found in the indicated prefixes; an unfinished tree does not establish equality."
    try:
        # Ascending n, with decreasing time shares so the cheaper sizes get
        # priority without letting one unfinished tree consume the whole run.
        # Wall-clock arithmetic affects scheduling only, never a ruler decision.
        for n in range(14, 29):
            now = time.monotonic()
            if now >= SEARCH_END:
                break
            end = min(SEARCH_END, now + (SEARCH_END - now) * 2 / (30 - n))
            stat = {"nodes": 0, "closed": 0, "exhausted": False}
            stats[n] = stat
            try:
                candidate = search(n, stat, end)
            except Deadline:
                continue
            if candidate is not None:
                verify(candidate, VERIFY_END)
                stat["nodes"] += 1
                witness = candidate
                status = "counterexample"
                note = "The independently verified ruler is strictly shorter than the certified integer optimum."
                break
    except Exception as exc:
        status = "error"
        witness = None
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    checked = (
        "For x_n < G_Z(n) modulo reflection, the first N classified preorder "
        "nodes of this script's deterministic DFS at each listed n; C counts "
        "LP-closed leaves, and other classified nodes are splits except for "
        "a verified witness: "
        + "; ".join(
            f"n={n}, G_Z={GZ[n]}, N={s['nodes']}, C={s['closed']}, "
            f"tree={'exhausted' if s['exhausted'] else 'partial'}"
            for n, s in stats.items()
        )
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
