```python
import time

START = time.monotonic()
SEARCH_END = START + 860
VERIFY_END = START + 890

import json
from functools import lru_cache
from itertools import combinations

popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def check_time(end=SEARCH_END):
    if time.monotonic() >= end:
        raise TimeoutError


def representatives(m, n, r):
    """Yield canonical assignments as 2m rows of r omitted colors from range(n)."""
    width = 2 * m
    if r == 0:
        yield ((),) * width
        return

    # A color's history records exactly which earlier rows omitted it. For a
    # fixed row order, the sequence of row tokens is a complete invariant under
    # color renaming: colors with equal histories are interchangeable, and each
    # token specifies how many colors to take from each history class.
    def token(h, row):
        x = h[row[0]]
        if r == 1:
            return x
        y = h[row[1]]
        return (x << width) | y if x >= y else (y << width) | x

    def add(h, row, bit):
        new = h.copy()
        for c in row:  # At most two entries.
            new[c] |= bit
        return new

    def choices(h):
        seen = set()  # At most C(8,2) tokens; choose the first realization.
        for row in combinations(range(n), r):
            check_time()
            t = token(h, row)
            if t not in seen:
                seen.add(t)
                yield row, t

    pairs, overlaps, target = [], [], []
    empty = [0] * n

    # Order pairs by decreasing within-pair omission overlap, then maximize
    # the token sequence over tied pair orders and both vertex orientations.
    # A better prefix always extends to a better order of the whole assignment.
    def better(pos, remaining, h):
        pending = remaining
        tried = set()
        bit = 1 << pos
        while pending:
            check_time()
            pick = pending & -pending
            pending ^= pick
            i = pick.bit_length() - 1
            if overlaps[i] != overlaps[pos // 2]:
                continue
            a, b = pairs[i]
            for left, right in ((a, b), (b, a)):
                if (left, right) in tried:
                    continue
                tried.add((left, right))
                x = token(h, left)
                if x != target[pos]:
                    if x > target[pos]:
                        return True
                    continue
                h1 = add(h, left, bit)
                y = token(h1, right)
                if y > target[pos + 1]:
                    return True
                if y == target[pos + 1] and remaining != pick:
                    if better(pos + 2, remaining ^ pick, add(h1, right, bit << 1)):
                        return True
        return False

    def grow(h):
        pos = 2 * len(pairs)
        bit = 1 << pos
        last = pos + 2 == width
        for a, x in choices(h):
            check_time()
            h1 = add(h, a, bit)
            for b, y in choices(h1):
                check_time()
                overlap = sum(c in b for c in a)
                if overlaps and overlap > overlaps[-1]:
                    continue
                # Cheap rejection if swapping just this pair improves the code.
                rev = token(h, b)
                if rev > x or (rev == x and token(add(h, b, bit), a) > y):
                    continue
                h2 = add(h1, b, bit << 1)
                if last and (1 << width) - 1 in h2:
                    continue  # An everywhere-omitted color makes the union smaller.
                pairs.append((a, b))
                overlaps.append(overlap)
                target.extend((x, y))
                if not better(0, (1 << len(pairs)) - 1, empty):
                    if last:
                        yield tuple(row for pair in pairs for row in pair)
                    else:
                        yield from grow(h2)
                del target[-2:]
                overlaps.pop()
                pairs.pop()

    yield from grow(empty)


def pair_count(masks):
    # used is the union of colors on completed pairs, not on earlier vertices
    # of the current pair. The two vertices are labeled even for equal lists.
    @lru_cache(maxsize=512)
    def count(i, used):
        check_time()
        a = masks[i] & ~used
        b = masks[i + 1] & ~used
        if i + 2 == len(masks):
            return popcount(a) * popcount(b)
        total = 0
        while a:
            check_time()
            x = a & -a
            a ^= x
            rest = b
            while rest:
                check_time()
                y = rest & -rest
                rest ^= y
                total += count(i + 2, used | x | y)
        return total

    try:
        return count(0, 0)
    finally:
        count.cache_clear()


def verify(m, k, n, omissions, claimed, baseline):
    check_time(VERIFY_END)
    # Rebuild explicit lists without using the counting routine's masks.
    lists = [[c + 1 for c in range(n) if c not in row] for row in omissions]
    if type(m) is not int or type(k) is not int or m < 1 or k < m:
        raise ValueError("invalid graph or list-size parameter")
    if len(lists) != 2 * m or any(len(row) != k or len(set(row)) != k for row in lists):
        raise ValueError("invalid list assignment")
    if len({c for row in lists for c in row}) != n:
        raise ValueError("incorrect union size")

    def direct(rows):
        placed = [None] * len(rows)

        def visit(v):
            check_time(VERIFY_END)
            if v == len(rows):
                return 1
            total = 0
            for c in rows[v]:
                check_time(VERIFY_END)
                for u in range(v):
                    check_time(VERIFY_END)
                    if u // 2 != v // 2 and placed[u] == c:
                        break
                else:
                    placed[v] = c
                    total += visit(v + 1)
            return total

        return visit(0)

    actual = direct(lists)
    common = direct([range(1, k + 1)] * (2 * m))
    if actual != claimed or common != baseline or actual >= common:
        raise ValueError("independent vertex enumeration did not confirm the counts and inequality")
    return {
        "m": m, "k": k,
        "lists_by_pair": [lists[i:i + 2] for i in range(0, 2 * m, 2)],
        "list_count": actual, "common_count": common,
    }


def main():
    records = []
    baselines = {}
    verifying = False

    def result(status, note, witness=None):
        coverage = "; ".join(
            "{}: {} {}".format(cell, "all" if done else "first", count)
            for cell, count, done in records
        )
        return {
            "status": status,
            "checked": (
                "(m,k,n), n=exact list-union size; counts are assignment orbits "
                "under color renaming, pair permutation and within-pair swaps; "
                "prefixes are in increasing lexicographic order of the canonical "
                "omission-row sequences yielded by representatives(): " + coverage
            ),
            "witness": witness,
            "note": note,
        }

    try:
        # Strict reading: exactly k distinct colors per vertex; lists may repeat.
        # Only instances are quotiented, never the labeled proper colorings.
        # The conjecture has no union bound: n <= k+2 is only our search range.
        # Handle zero and one omission per row before the two-omission cases.
        for r in (0, 1, 2):
            for m, k in ((3, 4), (3, 5), (4, 5), (4, 6)):
                check_time()
                n = k + r
                record = ["({},{},{})".format(m, k, n), 0, False]
                records.append(record)
                if (m, k) not in baselines:
                    baselines[m, k] = pair_count(((1 << k) - 1,) * (2 * m))
                baseline = baselines[m, k]
                palette = (1 << n) - 1
                for rows in representatives(m, n, r):
                    check_time()
                    masks = tuple(palette ^ sum(1 << c for c in row) for row in rows)
                    value = pair_count(masks)
                    if value < baseline:
                        verifying = True
                        witness = verify(m, k, n, rows, value, baseline)
                        record[1] += 1
                        return result("counterexample", "Independent vertex enumeration confirms the strict inequality.", witness)
                    record[1] += 1
                record[2] = True
    except TimeoutError:
        if verifying:
            return result("error", "A candidate could not be independently verified before the cutoff.")
        return result("none_found", "The search cutoff was reached without finding a strict inequality in the checked prefix.")
    except (ArithmeticError, LookupError, MemoryError, RuntimeError, TypeError, ValueError) as exc:
        return result("error", "Search failed with {}: {}.".format(type(exc).__name__, str(exc).rstrip(".")))
    return result("none_found", "No strict inequality occurred in the completed finite range.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")), flush=True)
```
