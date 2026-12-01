```python
import time

START = time.monotonic()
SEARCH_END = START + 825
VERIFY_END = START + 887
deadline = SEARCH_END

import json
from functools import lru_cache
from itertools import combinations


class TimeUp(Exception):
    pass


class VerificationCapacity(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


PATTERNS = tuple(
    tuple(int(c, 16) for c in s)
    for s in (
        "4231", "541632", "5276143", "5472163",
        "54821A9376", "5482A19376", "64821A9375", "6482A19375",
    )
)


def inversions(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1:])


def pattern_bounds(p):
    bounds = []
    for j, x in enumerate(p):
        lo = max((i for i in range(j) if p[i] < x),
                 key=p.__getitem__, default=-1)
        hi = min((i for i in range(j) if p[i] > x),
                 key=p.__getitem__, default=-1)
        bounds.append((lo, hi))
    return bounds


SPECS = [(p, inversions(p), pattern_bounds(p)) for p in PATTERNS]


def occurs(w, p, bounds):
    n, m = len(w), len(p)
    picked = [0] * m

    def visit(d, start):
        a, b = bounds[d]
        # Leave room in value order for the intervening pattern ranks.
        lo = p[d] if a < 0 else picked[a] + p[d] - p[a]
        hi = n - m + p[d] if b < 0 else picked[b] + p[d] - p[b]
        for j in range(start, n - m + d + 1):
            if lo <= w[j] <= hi:
                picked[d] = w[j]
                if d + 1 == m or visit(d + 1, j + 1):
                    return True
        return False

    return visit(0, 0)


def listed(w, k):
    return any(len(p) <= len(w) and pk <= k and occurs(w, p, bounds)
               for p, pk, bounds in SPECS)


def permutations_at(n, k, connected):
    """Lexicographic order at exact inversion count; connected = sum-indecomposable."""
    def visit(prefix, rest, need, high):
        tick()
        m = len(rest)
        if not m:
            if need == 0:
                yield prefix
            return
        suffix_max = (m - 1) * (m - 2) // 2
        for d in range(max(0, need - suffix_max), min(need, m - 1) + 1):
            x = rest[d]
            h = max(high, x)
            if connected:
                if m > 1 and h == len(prefix) + 1:
                    continue
                # With the suffix sorted, every cut h,...,n-1 is a sum
                # cut. Breaking each requires an adjacent exchange there;
                # the suffix has only need-d inversions available.
                if n - h > need - d:
                    continue
            yield from visit(prefix + (x,), rest[:d] + rest[d + 1:],
                             need - d, h)

    yield from visit((), tuple(range(1, n + 1)), k, 0)


@lru_cache(maxsize=None)
def encoding(n):
    spans = [(a, b) for a in range(n) for b in range(a + 1, n)]
    bits = (n * (n - 1) // 2).bit_length()
    stride = bits + 1
    guard = sum(1 << (stride * t + bits) for t in range(len(spans)))
    cost = [[0] * n for _ in range(n)]
    for i, j in spans:
        cost[i][j] = sum(1 << (stride * t) for t, (a, b) in enumerate(spans)
                         if a <= i and j <= b)
    return bits, guard, cost


def down(v):
    for i, x in enumerate(v):
        record = 0
        for j in range(i + 1, len(v)):
            y = v[j]
            if record < y < x:
                record = y
                yield v[:i] + (y,) + v[i + 1:j] + (x,) + v[j + 1:], i, j
                if y == x - 1:
                    break


@lru_cache(maxsize=16384)
def block_bad_bottom(w):
    # For a chain C, F_C(I) counts steps whose variable span lies in I.
    # An exponent vector e of the right degree is feasible iff
    # sum(e[i] for i in S) >= F_C(S) for every S: this is Hall's
    # condition for matching steps to variable copies. It suffices to
    # test intervals, since every step span is connected. Each bound
    # is tight: steps not contained in I can choose outside I.
    # Thus a universal chain is exactly one attaining every coordinate
    # minimum. Vectors add when a chain is extended by a common step.
    bits, guard, cost = encoding(len(w))
    layer = {w: 0}
    while layer:
        incoming = {}
        for v, f in layer.items():
            tick()
            for u, i, j in down(v):
                z = f + cost[i][j]
                old = incoming.get(u)
                if old is None:
                    incoming[u] = (z, True)
                    continue
                m, attained = old
                if m == z:
                    if not attained:
                        incoming[u] = (z, True)
                    continue
                # Guard bits prevent borrows across integer lanes.
                high = ((z | guard) - m) & guard  # marked lanes: z >= m
                if high != guard:
                    mask = high - (high >> bits)
                    new = z ^ ((z ^ m) & mask)
                    incoming[u] = (new, new == z)
        layer = {}
        for u, (m, attained) in incoming.items():
            if not attained:
                return u
            layer[u] = m
    return None


def bad_bottom(w):
    # Downward swaps cannot cross a direct-sum cut. Chains interleave
    # independent block chains, whose variable sets are disjoint, so
    # a universal chain exists for a bottom iff it does in each block.
    start = high = 0
    blocks = []
    for end, x in enumerate(w, 1):
        high = max(high, x)
        if high == end:
            if end - start > 1:
                blocks.append((start, tuple(y - start for y in w[start:end])))
            start = end
    for start, block in sorted(blocks, key=lambda item: -len(item[1])):
        u = block_bad_bottom(block)
        if u is not None:
            return w[:start] + tuple(start + y for y in u) + w[start + len(u):]
    return None


def standardize(values):
    ranks = {x: i for i, x in enumerate(sorted(values), 1)}
    return tuple(ranks[x] for x in values)


def literal_occurrence(w):
    for p in PATTERNS:
        tick()
        for ix in combinations(range(len(w)), len(p)):
            if standardize(tuple(w[i] for i in ix)) == p:
                return {"pattern": p, "positions": tuple(i + 1 for i in ix)}
    return None


def literal_verify(w, goal):
    """With a goal verify that pair is bad; without one verify all bottoms good."""
    n = len(w)
    # A monomial is its exponent vector in a carry-free integer radix.
    unit = [(n * n + 1) ** i for i in range(n - 1)]
    prefixes = ([] if goal is None else
                [sorted(goal[:k]) for k in range(1, n)])
    layer = {w: [{0}]}
    while layer:
        tick()
        if goal is not None and goal in layer:
            return len(layer[goal]) > 1
        if goal is None and any(len(family) > 1 for family in layer.values()):
            return False
        nxt = {}
        live = sum(len(s) for family in layer.values() for s in family)
        for v, family in layer.items():
            tick()
            for a in range(n):
                for b in range(a + 1, n):
                    x, y = v[a], v[b]
                    if x <= y or any(y < t < x for t in v[a + 1:b]):
                        continue
                    q = list(v)
                    q[a], q[b] = q[b], q[a]
                    q = tuple(q)
                    # An upward swap never decreases a sorted prefix
                    # coordinate, so this cannot discard a goal-to-w chain.
                    if any(any(s < t for s, t in zip(sorted(q[:k]), lower))
                           for k, lower in enumerate(prefixes, 1)):
                        continue
                    dest = nxt.setdefault(q, [])
                    variables = unit[a:b]
                    for s in family:
                        product = set()
                        for h, monomial in enumerate(s):
                            if h % 256 == 0:
                                tick()
                                if live + len(product) > 1_000_000:
                                    raise VerificationCapacity
                            for variable in variables:
                                product.add(monomial + variable)
                        # These are actual single-chain monomial sets.
                        # Discarding subsets is safe under any later
                        # multiplication, and never creates a new set.
                        if any(product <= other for other in dest):
                            continue
                        kept = []
                        for other in dest:
                            if other < product:
                                live -= len(other)
                            else:
                                kept.append(other)
                        kept.append(product)
                        live += len(product)
                        dest[:] = kept
        layer = nxt
    return goal is None


def verify_candidate(w, u):
    occurrence = literal_occurrence(w)
    if (occurrence is not None) != (u is None) or not literal_verify(w, u):
        raise RuntimeError("independent definition check disagreed")
    if u is None:
        return ({"top": w, "listed_occurrence": occurrence},
                "Direct monomial enumeration verified a universal chain for every reachable bottom.")

    witness = {"top": w, "bottom": u}
    try:
        for size in range(1, len(w)):
            seen = set()
            for ix in combinations(range(len(w)), size):
                tick()
                p = standardize(tuple(w[i] for i in ix))
                if p in seen:
                    continue
                seen.add(p)
                b = bad_bottom(p)
                if b is not None:
                    if literal_occurrence(p) is not None or not literal_verify(p, b):
                        raise RuntimeError("shorter witness failed independent verification")
                    witness["shortest_bad_subsequence"] = {
                        "positions": tuple(i + 1 for i in ix), "top": p, "bottom": b,
                    }
                    return witness, "Both the avoiding bad pair and a shortest bad subpattern were directly verified."
        witness["minimal_bad_top"] = True
        return witness, "The avoiding bad pair was directly verified and every proper subpattern was good."
    except (TimeUp, VerificationCapacity):
        return witness, "The avoiding bad pair was directly verified but subpattern minimization did not finish."


def main():
    global deadline
    # Separate allowances keep one expensive stream from starving the
    # opposite direction; n=14 also goes beyond both reported partial runs.
    streams = [(11, True), (12, True), (12, False), (14, False)]
    remaining = [135, 165, 385, 135]
    counts = [0] * len(streams)
    lasts = [None] * len(streams)

    def result(status, witness, note):
        parts = []
        for j, (n, containing) in enumerate(streams):
            kind = ("all listed-pattern-containing tops" if containing else
                    "sum-indecomposable tops avoiding all eight patterns")
            last = "" if lasts[j] is None else f", last={list(lasts[j])}"
            parts.append(f"n={n}, {kind}: first {counts[j]}{last}")
        return {"status": status,
                "checked": "Top decisions in (inversion count, lexicographic) order within each stream; "
                           + "; ".join(parts),
                "witness": witness, "note": note}

    try:
        for k in range(1 + 14 * 13 // 2):
            for j, (n, containing) in enumerate(streams):
                if remaining[j] <= 0 or time.monotonic() >= SEARCH_END:
                    continue
                if not (5 if containing else n - 1) <= k <= n * (n - 1) // 2:
                    continue
                begin = time.monotonic()
                deadline = min(SEARCH_END, begin + remaining[j])
                candidate = None
                try:
                    for w in permutations_at(n, k, not containing):
                        if listed(w, k) != containing:
                            continue
                        u = bad_bottom(w)
                        counts[j] += 1
                        lasts[j] = w
                        if (containing and u is None) or (not containing and u is not None):
                            candidate = (w, u)
                            break
                except TimeUp:
                    remaining[j] = 0
                else:
                    remaining[j] -= time.monotonic() - begin
                if candidate is not None:
                    deadline = VERIFY_END
                    witness, note = verify_candidate(*candidate)
                    return result("counterexample", witness, note)
        return result("none_found", None, "No counterexample occurred in the stated prefixes.")
    except TimeUp:
        return result("error", None, "A candidate was not reported because its direct verification timed out.")
    except VerificationCapacity:
        return result("error", None, "A candidate was not reported because direct verification exceeded its monomial storage limit.")
    except Exception as exc:
        return result("error", None, f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
