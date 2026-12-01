```python
import time

START = time.monotonic()

import json
from collections import Counter
from functools import lru_cache
from math import comb

SEARCH_END = START + 835
HARD_END = START + 880
deadline = SEARCH_END
completed = set()


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def upper(n, d):
    if d > n:
        return 0
    if d == 1:
        return n

    # For even d, puncture once before applying the sphere-packing bound.
    length = n - int(d % 2 == 0)
    volume = sum(comb(length, i) for i in range((d - 1) // 2 + 1))
    packing = length - (volume - 1).bit_length()

    # Project off the support of a minimum word of weight w. The kernel
    # has dimension one, and the residual distance is at least ceil(w/2):
    # compare each word and its sum with the minimum word.
    return min(packing, n - d + 1, 1 + upper(n - d, (d + 1) // 2))


def systematic_codes(n, k, d):
    """Cover all [n,k,>=d] codes up to unrestricted coordinate permutation."""
    parity_width = n - k

    def masks(groups, i, remaining, need, value):
        if need > remaining:
            return
        if i == len(groups):
            yield value
            return
        g = groups[i]
        remaining -= g.bit_count()
        # Positions in a group have identical columns in all previous rows.
        # Picking the first j of them represents every choice of j positions.
        while True:
            if need <= remaining:
                yield from masks(groups, i + 1, remaining, need, value)
            if not g:
                break
            bit = g & -g
            g ^= bit
            value |= bit
            need -= 1

    def visit(rows, words, groups, min_parity_weight):
        j = len(rows)
        for p in masks(groups, 0, parity_width, min_parity_weight, 0):
            tick()
            row = (1 << j) | (p << k)
            if any((row ^ w).bit_count() < d for w in words):
                continue
            new_rows = rows + (row,)
            if j + 1 == k:
                yield new_rows
                continue
            refined = tuple(h for g in groups for h in (g & p, g & ~p) if h)
            extended = words + tuple(w ^ row for w in words)
            # Systematic rows can be sorted by weight by permuting their
            # information coordinates along with them.
            yield from visit(new_rows, extended, refined, p.bit_count())

    yield from visit((), (0,), ((1 << parity_width) - 1,), d - 1)


@lru_cache(maxsize=None)
def optimum(n, d):
    for k in range(upper(n, d), 0, -1):
        rows = next(systematic_codes(n, k, d), None)
        if rows is not None:
            return rows
    raise ValueError("No repetition code found for a valid distance")


def arrange(rows, m, t):
    """Return a coordinate permutation attaining the diagonal bound, if any."""
    k = len(rows)
    columns = [
        sum(((r >> i) & 1) << j for j, r in enumerate(rows))
        for i in range(2 * m)
    ]
    odd = {v for v, count in Counter(columns).items() if count & 1}

    # For paired columns a,b the diagonal messages satisfy x.(a^b)=0.
    # Thus we need a quotient by at most k-t directions in which every
    # column multiplicity is even. In any successful quotient, an odd
    # type a must merge with some OTHER currently odd type b.
    def fold(odd_types, left):
        tick()
        if not odd_types:
            return ()
        if not left:
            return None
        a = min(odd_types)
        for b in sorted(odd_types - {a}):
            v = a ^ b
            pivot = 1 << (v.bit_length() - 1)
            after = set()
            for c in odd_types:
                image = c ^ v if c & pivot else c
                if image in after:
                    after.remove(image)
                else:
                    after.add(image)
            tail = fold(after, left - 1)
            if tail is not None:
                return ((pivot, v),) + tail
        return None

    directions = fold(odd, k - t)
    if directions is None:
        return None
    buckets = {}
    for i, c in enumerate(columns):
        for pivot, v in directions:
            if c & pivot:
                c ^= v
        buckets.setdefault(c, []).append(i)
    order = []
    partners = []
    for bucket in buckets.values():
        require(len(bucket) % 2 == 0, "Invalid column pairing")
        order.extend(bucket[::2])
        partners.extend(bucket[1::2])
    order.extend(partners)
    return tuple(
        sum(((row >> old) & 1) << new for new, old in enumerate(order))
        for row in rows
    )


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def distance_four(m):
    # An explicit parity check: distinct columns with a common top bit
    # exclude dependencies of sizes 1, 2, and 3. Each pair differs by 1.
    n = 2 * m
    top = 1 << (n - 1).bit_length()
    h = [top | (2 * i + b) for b in (0, 1) for i in range(m)]
    require(len(set(h)) == n and all(c & top for c in h),
            "Invalid distance-four parity check")
    require(n - rank(h) == upper(n, 4), "Distance-four upper bound mismatch")
    diagonal_rank = rank(h[i] ^ h[m + i] for i in range(m))
    require(m - diagonal_rank == m - 1, "Even-weight diagonal not attained")


def search_case(m, d):
    if d == 4:
        distance_four(m)
        return None

    D = optimum(m, (d + 1) // 2)
    G = optimum(2 * m, d)
    t, K = len(D), len(G)
    low = tuple(w | (w << m) for w in D)
    if d <= m:
        # Every word in this extra coset has weight exactly m.
        low += (((1 << m) - 1) << m,)
    require(len(low) <= K, "Constructed code exceeds unrestricted optimum")

    for k in range(K, len(low), -1):
        for rows in systematic_codes(2 * m, k, d):
            matched = arrange(rows, m, t)
            if matched is not None:
                return None if k == K else (D, G, matched)
    return None if len(low) == K else (D, G, low)


# Independent verifier. It uses actual words, a fixed diagonal, and echelon
# extensions; it does not call the primary code generator or pairing test.
def checked_span(rows, n, d):
    words = {0}
    for row in rows:
        tick()
        require(0 < row < 1 << n and row not in words, "Invalid generator")
        new = {row ^ w for w in words}
        require(all(w.bit_count() >= d for w in new), "Invalid minimum distance")
        words.update(new)
    return words


def directly_possible(m, d, t, target):
    """Can a target-dimensional code contain ANY doubled t-dimensional code?"""
    n = 2 * m
    half_d = (d + 1) // 2

    def extend(words, first, blocked, left):
        # Modulo the doubled subcode, every representative is unique with
        # its low t bits zero. Enumerate echelon bases in these free bits.
        for p in range(first, n - left + 1):
            free = ((1 << p) - 1) & ~blocked
            sub = free
            while True:
                tick()
                row = (1 << p) | sub
                if all((w ^ row).bit_count() >= d for w in words):
                    if left == 1:
                        return True
                    larger = words + tuple(w ^ row for w in words)
                    if extend(larger, p + 1, blocked | (1 << p), left - 1):
                        return True
                if sub == 0:
                    break
                sub = (sub - 1) & free
        return False

    def halves(j, words, first_tail):
        tick()
        if j == t:
            doubled = tuple(w | (w << m) for w in words)
            return extend(doubled, t, (1 << t) - 1, target - t)

        # A simultaneous permutation of coordinate pairs puts the half-code
        # in systematic form. Permuting pivot pairs lets us sort its tails.
        for tail in range(first_tail, 1 << (m - t)):
            row = (1 << j) | (tail << t)
            new = tuple(w ^ row for w in words)
            if all(w.bit_count() >= half_d for w in new):
                if halves(j + 1, words + new, tail):
                    return True
        return False

    return halves(0, (0,), 0)


def verify(m, d, hit):
    D, G, best = hit
    t, K, K_diag = len(D), len(G), len(best)
    checked_span(D, m, (d + 1) // 2)
    checked_span(G, 2 * m, d)
    words = checked_span(best, 2 * m, d)
    mask = (1 << m) - 1
    require(sum((w & mask) == (w >> m) for w in words) == 1 << t,
            "Incorrect diagonal intersection size")
    require(t <= K_diag < K, "No strict dimension gap")

    # This alone re-proves the refutation without trusting either optimum:
    # D and G give lower bounds t and K. Any conjectured optimum would
    # contain a (K_diag+1)-subspace containing t doubled dimensions.
    require(not directly_possible(m, d, t, K_diag + 1),
            "Independent enumeration found a forbidden extension")
    return {
        "m": m, "d": d, "t": t, "K": K, "K_diag": K_diag,
        "coordinate_encoding": "Integer bit i is coordinate i, starting at zero.",
        "half_generator": D,
        "unrestricted_generator": G,
        "diagonal_optimum_generator": best,
        "independently_excluded_dimension_with_at_least_t_diagonal": K_diag + 1,
    }


def cost(m, d):
    if d == 4:
        return 0
    # Estimate the number of systematic row choices before distance pruning.
    def estimate(n, dist):
        k = upper(n, dist)
        p = n - k
        choices = sum(comb(p, i) for i in range(dist - 1, p + 1))
        return (p - dist + 2) * choices ** (k - 1)
    return estimate(m, (d + 1) // 2) + estimate(2 * m, d)


def coverage():
    if not completed:
        return "No completed (m,d) cases."
    parts = []
    for m in sorted({m for m, d in completed}):
        ds = sorted(d for mm, d in completed if mm == m)
        intervals = []
        first = prev = ds[0]
        for x in ds[1:] + [ds[-1] + 2]:
            if x != prev + 1:
                intervals.append(str(first) if first == prev else f"{first}..{prev}")
                first = x
            prev = x
        parts.append(f"m={m}: d=" + ",".join(intervals))
    return "Completed pairs (inclusive ranges): " + "; ".join(parts)


def result(status, note, witness=None):
    return {"status": status, "checked": coverage(), "witness": witness, "note": note}


def main():
    global deadline
    cases = sorted(
        ((m, d) for m in range(2, 13) for d in range(4, 2 * m + 1)
         if (m, d) != (7, 5)),
        key=lambda case: (cost(*case), case),
    )
    # Revisit expensive cases after cheap ones have had a chance to finish.
    for seconds in (1, 8, 64, 900):
        for m, d in cases:
            if (m, d) in completed:
                continue
            now = time.monotonic()
            if now >= SEARCH_END:
                return result("none_found", "Only fully decided cases are listed.")
            deadline = min(SEARCH_END, now + seconds)
            try:
                hit = search_case(m, d)
            except OutOfTime:
                continue
            if hit is not None:
                deadline = HARD_END
                try:
                    witness = verify(m, d, hit)
                except OutOfTime:
                    return result("error", f"Independent verification timed out at m={m}, d={d}.")
                completed.add((m, d))
                return result("counterexample",
                              "Direct enumeration independently excludes the required extension.",
                              witness)
            completed.add((m, d))
        if len(completed) == len(cases):
            break
    return result("none_found", "Both optima coincide in every listed case.")


if __name__ == "__main__":
    try:
        answer = main()
    except Exception as exc:
        answer = result("error", f"Search failed with {type(exc).__name__}: {exc}.")
    print(json.dumps(answer, separators=(",", ":")))
```
