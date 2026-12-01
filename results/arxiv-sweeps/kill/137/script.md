```python
from time import monotonic

START = monotonic()

import json
from fractions import Fraction
from functools import lru_cache
from heapq import nsmallest
from itertools import combinations, permutations
from math import comb, perm

SEARCH_END = START + 810
VERIFY_END = START + 885
ONE = Fraction(1)
Q = Fraction(1, 2)
T = Fraction(1, 3)
KEEP = 4096

# No term-by-term checked range was reported. Search the suggested box first,
# then its enlargement, retaining trailing zeros in both.
BOXES = ((6, 4, 12), (7, 5, 14))


class Deadline(Exception):
    pass


def tick(end):
    if monotonic() >= end:
        raise Deadline


def object_count(p):
    # For one equal-height block of g upper boxes, each entry is either its
    # own lower entry or one of m available other labels. Earlier blocks used
    # distinct labels disjoint from all lower entries in and after this block.
    # This count is used ONLY to schedule cases, never to infer a histogram.
    n = len(p)
    lower_width = n
    count = 1
    for j in range(1, p[0] + 1):
        m = n - lower_width
        width = sum(h >= j for h in p)
        i = 0
        while i < width:
            k = i + 1
            while k < width and p[k] == p[i]:
                k += 1
            g = k - i
            count *= sum(comb(g, b) * perm(m, b)
                         for b in range(min(g, m) + 1))
            i = k
        lower_width = width
    return count


def ordered_cases(tier, end):
    max_n, max_h, max_size = BOXES[tier]

    def parts(n, prefix, ceiling, left):
        tick(end)
        if len(prefix) == n:
            yield prefix
            return
        for v in range(min(ceiling, left) + 1):
            yield from parts(n, prefix + (v,), v, left - v)

    def candidates(after):
        for n in range(2, max_n + 1):
            for p in parts(n, (), max_h, max_size):
                tick(end)
                size = sum(p)
                if tier:
                    a, b, c = BOXES[tier - 1]
                    if n <= a and p[0] <= b and size <= c:
                        continue
                key = (object_count(p), size, n, p)
                if after is None or key > after:
                    yield key

    after = None
    while True:
        tick(end)
        batch = nsmallest(32, candidates(after))
        for key in batch:
            tick(end)
            yield key[-1]
        if len(batch) < 32:
            return
        after = batch[-1]


@lru_cache(maxsize=512)
def factor(s, m, skipped, wraps):
    # Exact specialization of (1-t)t^skipped q^(s*wraps)/(1-q^s t^m).
    return Fraction(2 * (1 if wraps else 2**s) * 3**(m - 1 - skipped),
                    2**s * 3**m - 1)


def filling_weights(p, end):
    n = len(p)
    rows = [list(range(1, n + 1))]
    cells = []
    for j in range(1, p[0] + 1):
        width = sum(h >= j for h in p)
        rows.append([0] * width)
        for i in range(width):
            left = tuple(k for k in range(i) if p[k] == p[i])
            right = tuple(k for k in range(i + 1, n) if j - 1 <= p[k] < p[i])
            cells.append((j, i, left, right))
    powers = [0] * n

    def visit(pos, weight):
        tick(end)
        if pos == len(cells):
            yield tuple(powers), weight
            return
        j, i, left, right = cells[pos]
        row, low = rows[j], rows[j - 1]
        d = low[i]
        # The basement participates in all stated adjacent-row conditions.
        blocked = set(row[:i]) | set(low[i + 1:]) | {low[k] for k in left}
        # S counts boxes, not distinct values.
        bs = [row[k] for k in left if row[k] != low[k]] + [low[k] for k in right]
        for a in range(1, n + 1):
            tick(end)
            if a in blocked:
                continue
            w = weight
            if a != d:
                if a < d:
                    c = sum(a < b < d for b in bs)
                else:
                    c = sum(b < d or b > a for b in bs)
                w *= factor(p[i] - j + 1, len(bs) + 1, c, a > d)
            row[i] = a
            powers[a - 1] += 1
            yield from visit(pos + 1, w)
            powers[a - 1] -= 1

    yield from visit(0, ONE)


def queue_weights(p, end):
    # Generate upwards from the prescribed bottom labels. The matching is
    # part of the object; no extra ordering of equal-label strands is counted.
    n, height = len(p), p[0]
    cols = set(range(n))

    def grow(j, lower, powers, weight):
        tick(end)
        if j >= height:
            yield powers, weight
            return
        labels = sorted({h for h in lower if h > j}, reverse=True)

        def group(g, upper, free, w):
            tick(end)
            if g == len(labels):
                xp = tuple(a + int(h != 0) for a, h in zip(powers, upper))
                yield from grow(j + 1, upper, xp, w)
                return
            h = labels[g]
            ds = tuple(i for i, v in enumerate(lower) if v == h)
            src = [0] * len(ds)
            holes = cols - free - {i for i, v in enumerate(upper) if v}

            def placements(i, unused):
                tick(end)
                if i == len(ds):
                    yield tuple(src)
                    return
                # A source over ANY currently free lower ball must go straight
                # down. Thus for target ds[i] only its own site or a hole works.
                for c in (ds[i], *unused):
                    src[i] = c
                    yield from placements(i + 1, unused - {c})

            for cs in placements(0, holes):
                tick(end)
                nxt = upper[:]
                avail = free - {c for c, d in zip(cs, ds) if c == d}
                w1 = w
                # Strict reading: reserve all of this group's verticals first;
                # right-to-left is ordinary column order, skipping is cyclic.
                for c, d in sorted(zip(cs, ds), reverse=True):
                    nxt[c] = h
                    if c != d:
                        k = sum(0 < (b - c) % n < (d - c) % n for b in avail)
                        w1 *= factor(h - j, len(avail), k, d < c)
                        avail.remove(d)
                yield from group(g + 1, nxt, avail, w1)

        yield from group(0, [0] * n, {i for i, h in enumerate(lower) if h}, weight)

    yield from grow(1, p, tuple(int(h != 0) for h in p), ONE)


def discrepancy(p, end):
    # A pass counts a contiguous interval of keys. If storage fills, shrink
    # the upper endpoint: no count for a retained key has ever been discarded.
    # Replay the streams above that endpoint rather than keep an unbounded map.
    after = None
    while True:
        tick(end)
        counts = {}
        cut = None
        for side, stream in enumerate((filling_weights, queue_weights)):
            for xp, w in stream(p, end):
                tick(end)
                key = (xp, w.numerator, w.denominator)
                if after is not None and key <= after:
                    continue
                if cut is not None and key > cut:
                    continue
                pair = counts.get(key)
                if pair is None:
                    pair = counts[key] = [0, 0]
                pair[side] += 1
                if len(counts) == 2 * KEEP:
                    keys = sorted(counts)
                    cut = keys[KEEP - 1]
                    for old in keys[KEEP:]:
                        tick(end)
                        del counts[old]
        for key, pair in counts.items():
            tick(end)
            if pair[0] != pair[1]:
                return key, tuple(pair)
        if cut is None:
            return None
        after = cut


def verify_fillings(p, xp, wanted, end):
    # Independent row-permutation enumeration, with the original factor formula.
    n, height = len(p), p[0]
    rows = [tuple(range(1, n + 1))]
    count, sample = 0, None

    def visit(j, remaining, weight):
        nonlocal count, sample
        tick(end)
        if j > height:
            if not any(remaining) and weight == wanted:
                count += 1
                if sample is None:
                    sample = list(rows[1:])
            return
        low = rows[-1]
        width = sum(h >= j for h in p)
        for row in permutations(range(1, n + 1), width):
            tick(end)
            if any(remaining[a - 1] == 0 for a in row):
                continue
            if any(a == b and (k > i or (k < i and p[k] == p[i]))
                   for i, a in enumerate(row) for k, b in enumerate(low)):
                continue
            rem = list(remaining)
            w = weight
            for i, a in enumerate(row):
                rem[a - 1] -= 1
                d = low[i]
                if a == d:
                    continue
                s_values = []
                for k, b in enumerate(row):
                    if k < i and p[k] == p[i] and b != low[k]:
                        s_values.append(b)
                for k, b in enumerate(low):
                    if k > i and j - 1 <= p[k] < p[i]:
                        s_values.append(b)
                c = sum(a < b < d or b < d < a or d < a < b for b in s_values)
                s = p[i] - j + 1
                w *= (Q**(s * int(a > d)) * T**c * (1 - T)
                      / (1 - Q**s * T**(len(s_values) + 1)))
            if any(v > height - j for v in rem):
                continue
            rows.append(row)
            visit(j + 1, rem, w)
            rows.pop()

    visit(1, xp, ONE)
    return count, sample


def verify_queues(p, xp, wanted, end):
    # Independently choose UNLABELLED layouts, then try injections downwards
    # and test their legality. Do not use the inverse placement construction.
    n, height = len(p), p[0]
    tick(end)
    if height == 0:
        ok = not any(xp) and wanted == 1
        return int(ok), {"rows_bottom_up": [], "edges": []} if ok else None

    rows = [()] * (height + 1)
    rows[1] = tuple(i for i, h in enumerate(p) if h)
    path = []
    count, sample = 0, None

    def descend(r, labels, weight):
        nonlocal count, sample
        tick(end)
        if r == 1:
            if tuple(labels.get(i, 0) for i in range(n)) == p and weight == wanted:
                count += 1
                if sample is None:
                    sample = {
                        "rows_bottom_up": [[c + 1 for c in row] for row in rows[1:]],
                        "edges": list(path),
                    }
            return
        upper, lower = rows[r], rows[r - 1]
        groups = sorted(set(labels.values()), reverse=True)
        for image in permutations(lower, len(upper)):
            tick(end)
            dst = dict(zip(upper, image))
            below = dict.fromkeys(lower, r - 1)
            for c, d in dst.items():
                below[d] = labels[c]
            if r == 2 and any(below.get(i, 0) != p[i] for i in range(n)):
                continue
            free = set(lower)
            legal = True
            w = weight
            for h in groups:
                sources = {c for c in upper if labels[c] == h}
                forced = sources & free
                if any(dst[c] != c for c in forced):
                    legal = False
                    break
                free -= forced
                for c in sorted(sources - forced, reverse=True):
                    d = dst[c]
                    if d not in free:
                        legal = False
                        break
                    k = 0
                    b = (c + 1) % n
                    while b != d:
                        tick(end)
                        k += int(b in free)
                        b = (b + 1) % n
                    e = h - r + 1
                    w *= ((1 - T) * T**k * Q**(e * int(d < c))
                          / (1 - Q**e * T**len(free)))
                    free.remove(d)
                if not legal:
                    break
            if legal:
                mark = len(path)
                # Edge format: [source row, source col, target col, label],
                # with one-based columns and target row = source row - 1.
                path.extend((r, c + 1, dst[c] + 1, labels[c]) for c in upper)
                descend(r - 1, below, w)
                del path[mark:]

    def layouts(r, remaining):
        tick(end)
        if any(v < 0 or v > height - r + 1 for v in remaining):
            return
        if r > height:
            descend(height, dict.fromkeys(rows[height], height), ONE)
            return
        width = sum(h >= r for h in p)
        for occ in combinations(range(n), width):
            tick(end)
            rows[r] = occ
            layouts(r + 1, tuple(v - int(i in occ) for i, v in enumerate(remaining)))

    layouts(2, tuple(v - int(p[i] > 0) for i, v in enumerate(xp)))
    return count, sample


def main():
    completed = [0, 0]
    verifying = False
    current = None

    def result(status, note, witness=None):
        checked = (
            "At q=1/2,t=1/3, full specialized weight-multiset comparisons for "
            f"the first {completed[0]} partitions of A and the first {completed[1]} "
            "of B minus A; A: 2<=length<=6, largest<=4, sum<=12; "
            "B: 2<=length<=7, largest<=5, sum<=14; nonnegative parts with "
            "trailing zeros retained, each tier ordered increasingly by "
            "(number of restricted fillings, sum, length, lexicographic parts)."
        )
        if witness is not None:
            checked += f" Also independently counted the witness key for {current}."
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for tier in range(len(BOXES)):
            for current in ordered_cases(tier, SEARCH_END):
                tick(SEARCH_END)
                mismatch = discrepancy(current, SEARCH_END)
                if mismatch is None:
                    completed[tier] += 1
                    continue
                verifying = True
                (xp, num, den), first_counts = mismatch
                wanted = Fraction(num, den)
                nf, filling = verify_fillings(current, xp, wanted, VERIFY_END)
                nq, queue = verify_queues(current, xp, wanted, VERIFY_END)
                if (nf, nq) != first_counts or nf == nq:
                    return result("error", f"Independent recount disagreed for {current}.")
                witness = {
                    "lambda": current,
                    "q": "1/2",
                    "t": "1/3",
                    "x_exponents": xp,
                    "rational_factor": str(wanted),
                    "filling_multiplicity": nf,
                    "queue_multiplicity": nq,
                    "example_filling_rows_above_basement_bottom_up": filling,
                    "example_queue": queue,
                }
                return result(
                    "counterexample",
                    "Unequal multiplicities at this pole-free specialization rule out a weight-preserving bijection.",
                    witness,
                )
        return result("none_found", "The specialized multisets agreed throughout both tiers, which does not prove symbolic equality.")
    except Deadline:
        if verifying:
            return result("error", f"Time expired during independent verification for {current}, so no witness is reported.")
        return result("none_found", "The search budget expired with no discrepancy in the completed comparisons.")
    except Exception as exc:
        return result("error", f"Search failed for {current} with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":"), allow_nan=False))
```
