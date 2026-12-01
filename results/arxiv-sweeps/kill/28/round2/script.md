```python
#!/usr/bin/env python3
"""Search the unresolved parities first, then test the literal all-odd case.

Use signs relative to the midpoint of each coordinate. A seed box has side
2 on each even axis and 3 on each odd axis: one vertex per sign vector.
Search for a tight seed path, then inflate its sign cells to arbitrary sizes.
"""

import json
import time
from array import array
from functools import lru_cache
from itertools import product
from math import prod

DEADLINE = time.monotonic() + 870


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError("Wall-time limit reached")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def neg(s):
    return tuple(-x for x in s)


def U(d):
    require(len(d) == 3 and all(type(x) is int and x >= 2 for x in d),
            "Invalid box")
    n = prod(d)
    return sum((n // x) * (x * x // 2) for x in d) - sum(x % 2 == 0 for x in d)


def proposed_twice_M(d):
    k = sum(x % 2 == 0 for x in d)
    return 2 * U(d) - ((1 << k) - 2)


def loss(s, t, p):
    # At nearest-to-center representatives, this is R(s)+R(t)-dist(s,t),
    # where R is Manhattan distance to the geometric center.
    return sum(1 + odd for x, y, odd in zip(s, t, p) if x == y and x != 0)


def even_class(s, p):
    bits = tuple(x for x, odd in zip(s, p) if not odd)
    return min(bits, neg(bits))


def upper(d, classes):
    # Sum_v 2R(v) is U+k. Distinct endpoints cost at least k in total,
    # or at least 1 if the center is a single vertex. Moving between
    # different even-sign classes modulo negation fails to cross at least
    # one even midpoint and costs at least one more unit. Every class occurs.
    return U(d) - int(all(x % 2 for x in d)) - (classes - 1)


def search_seed(p):
    cells = tuple(product(*[(-1, 0, 1) if odd else (-1, 1) for odd in p]))
    n = len(cells)
    odd_box = all(p)
    classes = len({even_class(s, p) for s in cells})
    mirror = [cells.index(neg(s)) for s in cells]
    near = {i for i, s in enumerate(cells)
            if all(not odd or x == 0 for x, odd in zip(s, p))}
    near_mask = sum(1 << i for i in near)
    costs = [[loss(s, t, p) for t in cells] for s in cells]
    moves = [sorted(range(n), key=row.__getitem__) for row in costs]

    # In the all-odd box try reflected pairs followed by the unique center.
    # Otherwise the search is unrestricted: tightness forces central
    # endpoints, and coordinate reflections can fix the first one.
    if odd_box:
        start = cells.index((-1, 0, 0))
        prefix = (start, mirror[start])
    else:
        start = min(near)
        prefix = (start,)
    remaining = ((1 << n) - 1) ^ sum(1 << i for i in prefix)
    if odd_box:
        remaining ^= near_mask

    @lru_cache(maxsize=250000)
    def visit(last, unused, budget):
        tick()
        if not unused:
            if odd_box:
                return (cells.index((0, 0, 0)),)
            return () if last in near else None
        if not odd_box and not (unused & near_mask):
            return None
        for j in moves[last]:
            cost = costs[last][j]
            if cost > budget:
                break
            if not (unused >> j) & 1:
                continue
            block = (j, mirror[j]) if odd_box else (j,)
            rest = unused ^ sum(1 << i for i in block)
            tail = visit(block[-1], rest, budget - cost)
            if tail is not None:
                return block + tail
        return None

    tail = visit(prefix[-1], remaining, classes - 1)
    visit.cache_clear()
    path = None if tail is None else tuple(cells[i] for i in prefix + tail)
    return path, classes


def insertion_sites(path, p):
    # Assign each antipodal pair of cells to one lossless incident edge.
    # After s insert (-s,s) pairs; before s insert (s,-s) pairs. The
    # interface still has the old signs, even if both ends use this edge.
    require(len(set(path)) == len(path) == prod(2 + odd for odd in p),
            "Seed is not a permutation")
    used, sites = set(), {}
    for i, s in enumerate(path):
        tick()
        r = neg(s)
        if s == r or s in used:
            continue
        if i + 1 < len(path) and loss(s, path[i + 1], p) == 0:
            sites[i] = "after"
        elif i and loss(path[i - 1], s, p) == 0:
            sites[i] = "before"
        else:
            continue
        used.update((s, r))
    require(all(s in used or s == neg(s) for s in path),
            "No lossless insertion site for a reflected pair")
    return sites


def lift(d, path, sites):
    for i, s in enumerate(path):
        tick()
        ranges, anchor = [], []
        for x, side in zip(s, d):
            q, odd = divmod(side, 2)
            if x < 0:
                ranges.append(range(1, q + 1))
                anchor.append(q)
            elif x > 0:
                ranges.append(range(q + odd + 1, side + 1))
                anchor.append(q + odd + 1)
            else:
                ranges.append((q + 1,))
                anchor.append(q + 1)
        anchor = tuple(anchor)
        site = sites.get(i)
        if site != "before":
            yield anchor
        if site:
            for v in product(*ranges):
                tick()
                if v != anchor:
                    w = tuple(side + 1 - x for x, side in zip(v, d))
                    yield from ((w, v) if site == "after" else (v, w))
        if site == "before":
            yield anchor


def lifted_score(q, p, path):
    # In a noncentral half-axis the doubled radii are 1,3,...,2q-1
    # (even) or 2,4,...,2q (odd). Their mean is q+p. All inserted
    # edges are lossless, and the endpoints and costly edges stay anchored.
    mass = 0
    for s in path:
        tick()
        size = prod(h if x else 1 for h, x in zip(q, s))
        mass += size * sum(h + odd for h, odd, x in zip(q, p, s) if x)
    endpoints2 = sum(1 + odd for s in (path[0], path[-1])
                     for odd, x in zip(p, s) if x)
    require(endpoints2 % 2 == 0, "Nonintegral endpoint cost")
    return mass - endpoints2 // 2 - sum(
        loss(s, t, p) for s, t in zip(path, path[1:]))


def direct_check(d, path, sites):
    # Independently score the actual ordering. Bound every ordering by
    # counting crossings of unit cuts, without using the radius formula.
    vertices = list(product(*(range(1, side + 1) for side in d)))
    ordering = list(lift(d, path, sites))
    require(len(ordering) == len(vertices) and set(ordering) == set(vertices),
            "Inflation did not visit every vertex exactly once")
    score = 0
    for a, b in zip(ordering, ordering[1:]):
        tick()
        score += sum(abs(x - y) for x, y in zip(a, b))

    n = len(vertices)
    cap, endpoint_charge = 0, [0] * n
    balanced = []
    for axis, side in enumerate(d):
        for cut in range(1, side):
            tick()
            left = [v[axis] <= cut for v in vertices]
            count = sum(left)
            if 2 * count == n:
                cap += n - 1
                balanced.append(left)
            else:
                small = 2 * count < n
                cap += 2 * min(count, n - count)
                for j, on_left in enumerate(left):
                    tick()
                    endpoint_charge[j] += on_left == small
    # An unbalanced cut has at most two crossings per small-side vertex,
    # less one for each endpoint there. On the balanced cuts an edge can
    # cross all of them only within one complementary pair of bit patterns.
    patterns = set(zip(*balanced)) if balanced else {()}
    pairs = {min(b, tuple(not x for x in b)) for b in patterns}
    cap -= sum(sorted(endpoint_charge)[:2]) + len(pairs) - 1
    require(score == cap, "Direct ordering and independent upper bound differ")
    return score


def exact_small_max(d):
    # Independent unrestricted subset DP if an even-volume seed misses.
    v = list(product(*(range(1, x + 1) for x in d)))
    n = len(v)
    require(n <= 18, "Subset DP outside its memory limit")
    dist = [[sum(abs(x - y) for x, y in zip(a, b)) for b in v] for a in v]
    dp = array("h", [-1]) * (n * (1 << n))
    for mask in range(1, 1 << n):
        tick()
        ends = mask
        while ends:
            bit = ends & -ends
            ends ^= bit
            j = bit.bit_length() - 1
            prev = mask ^ bit
            best, options = 0, prev
            while options:
                b = options & -options
                options ^= b
                i = b.bit_length() - 1
                best = max(best, dp[n * prev + i] + dist[i][j])
            dp[n * mask + j] = best
    return max(dp[-n:])


def run(checked):
    for k in (1, 2, 3, 0):
        tick()
        p = (0,) * k + (1,) * (3 - k)
        seed = tuple(2 + x for x in p)
        path, classes = search_seed(p)
        if path is None:
            require(k != 0, "All-odd paired construction failed")
            m = exact_small_max(seed)
            require(2 * m != proposed_twice_M(seed),
                    "Subset DP contradicts seed nonattainment")
            checked.append(f"exact M for seed {seed} by unrestricted subset DP")
            return "counterexample", {"sides": seed, "M": m}, (
                "The independently computed maximum differs from the prediction.")

        sites = insertion_sites(path, p)
        discrepancy = None
        # These are polynomial identity tests, not extrapolated samples.
        # With d_i=2q_i+p_i, every cell mass, each term of U, and the
        # upper bound have degree <=2 in EACH q_i; losses are constant.
        # Three distinct nodes per variable determine the entire polynomial.
        for q in product((1, 2, 3), repeat=3):
            tick()
            d = tuple(2 * h + odd for h, odd in zip(q, p))
            m = lifted_score(q, p, path)
            require(m == upper(d, classes), "Lift does not certify optimality")
            delta = 2 * m - proposed_twice_M(d)
            if discrepancy is None:
                discrepancy = delta
            require(discrepancy == delta, "Discrepancy is parameter dependent")

        for q in ((1, 1, 1), (2, 3, 4)):
            tick()
            d = tuple(2 * h + odd for h, odd in zip(q, p))
            require(direct_check(d, path, sites) == lifted_score(q, p, path),
                    "Direct and closed-form scores disagree")
        checked.append(f"all boxes with exactly {k} even sides, up to axis "
                       f"permutation, by a tight sign-cell lift (2M minus "
                       f"twice the predicted M = {discrepancy})")
        if discrepancy:
            m = direct_check(seed, path, sites)
            require(2 * m != proposed_twice_M(seed), "Witness did not refute formula")
            witness = {"sides": seed, "k": k, "U3": U(seed), "M": m,
                       "predicted_M_times_2": proposed_twice_M(seed),
                       "ordering": list(lift(seed, path, sites))}
            note = (f"The literal all-odd formula predicts gap -1/2, but the "
                    f"verified gap is {U(seed) - m}." if k == 0 else
                    "The verified optimal ordering refutes the proposed formula.")
            return "counterexample", witness, note
    return "none_found", None, "The certified optima agree throughout the search."


if __name__ == "__main__":
    checked = []
    try:
        status, witness, note = run(checked)
    except (TimeoutError, ValueError, MemoryError) as exc:
        status, witness = "error", None
        note = (str(exc) or type(exc).__name__).rstrip(".") + "."
    print(json.dumps({"status": status,
                      "checked": "; ".join(checked) or "No completed family",
                      "witness": witness, "note": note}, separators=(",", ":")))
```
