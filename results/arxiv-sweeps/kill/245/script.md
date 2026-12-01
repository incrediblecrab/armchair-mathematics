```python
import time

START = time.monotonic()

import sys
sys.dont_write_bytecode = True

import json
from itertools import chain

SEARCH_END = START + 865
VERIFY_END = START + 880
POOL_CAP = 160
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class BudgetExpired(Exception):
    pass


def check(deadline):
    if time.monotonic() >= deadline:
        raise BudgetExpired("wall-time budget reached")


def cycle_shapes(total, least=2):
    """Stream partitions into nontrivial cycle lengths, including 2-cycles."""
    check(VERIFY_END)
    if total == 0:
        yield ()
        return
    for length in range(least, total + 1):
        check(VERIFY_END)
        rest = total - length
        if rest == 0 or rest >= length:
            for tail in cycle_shapes(rest, length):
                check(VERIFY_END)
                yield (length,) + tail


def small_clique(pool, goal, deadline):
    """Exact clique decision on a complete, size-capped extension pool."""
    if len(pool) < goal:
        return None

    adj = [0] * len(pool)
    for i, row in enumerate(pool):
        check(deadline)
        for j in range(i):
            check(deadline)
            if popcount(row & pool[j]) == 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    def find(vertices, need):
        check(deadline)
        if popcount(vertices) < need:
            return None
        if need == 1:
            i = (vertices & -vertices).bit_length() - 1
            return (pool[i],)

        # Each color class is independent. A prefix ending in color c
        # therefore cannot contain a clique of more than c vertices.
        order = []
        uncolored = vertices
        color = 0
        while uncolored:
            check(deadline)
            color += 1
            layer = uncolored
            while layer:
                check(deadline)
                bit = layer & -layer
                i = bit.bit_length() - 1
                order.append((color, bit, i))
                uncolored ^= bit
                layer = (layer ^ bit) & ~adj[i]

        for bound, bit, i in reversed(order):
            check(deadline)
            if bound < need:
                break
            tail = find(vertices & adj[i], need - 1)
            if tail is not None:
                return (pool[i],) + tail
            vertices ^= bit
        return None

    return find((1 << len(pool)) - 1, goal)


def search_root(n, k, shape, deadline, cursor):
    # Cell (input i, output a), both zero-based, is bit i*n+a.
    low = (1 << n) - 1
    full = (1 << (n * n)) - 1
    value_zero = sum(1 << (i * n) for i in range(n))
    base = (tuple(low << (i * n) for i in range(n)) +
            tuple(value_zero << a for a in range(n)))
    identity = sum(1 << (i * n + i) for i in range(n))

    # Relabel outputs to make one row the identity. Each other row fixes
    # exactly one input, so at least ceil((k-1)/n) fix the same input.
    # Conjugation moves it to 0 and puts ONE such row in cycle normal form.
    # The other rows are not required to have its cycle type or its inverse.
    forced = 1 + (k - 1 + n - 1) // n
    second = 1
    start = 1
    for length in shape:
        check(deadline)
        for j in range(length):
            check(deadline)
            second |= 1 << ((start + j) * n + start + (j + 1) % length)
        start += length

    def exact_cover(requirements, available, picked, lower):
        check(deadline)
        if (picked | available) <= lower:
            return
        if not requirements:
            if picked > lower:
                yield picked
            return

        # Hit each input, output, and preceding permutation exactly once.
        smallest = n + 1
        options = 0
        for mask in requirements:
            check(deadline)
            bits = mask & available
            size = popcount(bits)
            if size == 0:
                return
            if size < smallest:
                smallest, options = size, bits
                if size == 1:
                    break

        while options:
            check(deadline)
            bit = options & -options
            options ^= bit
            forbidden = 0
            remaining = []
            for mask in requirements:
                check(deadline)
                if mask & bit:
                    forbidden |= mask
                else:
                    remaining.append(mask)
            yield from exact_cover(remaining, available & ~forbidden,
                                   picked | bit, lower)

    def candidates(rows):
        req = base + rows
        last = rows[-1] if len(rows) > 2 else 0
        # After the two seeds, order rows fixing 0 first, then all others,
        # with increasing masks within each group. When both choices are
        # legal, explore ending the fixed-0 group before enlarging it.
        if len(rows) >= forced:
            lower = 0 if last & 1 else last
            yield from exact_cover(req, full ^ 1, 0, lower)
        if last == 0 or last & 1:
            yield from exact_cover(req, (full ^ low) | 1, 0, last)

    def visit(rows):
        check(deadline)
        if len(rows) == k:
            return rows

        stream = candidates(rows)
        if len(rows) >= max(forced, n - 2):
            head = []
            for row in stream:
                check(deadline)
                head.append(row)
                if len(head) > POOL_CAP:
                    break
            if len(head) <= POOL_CAP:
                # The stream was exhausted. A clique here is equivalent to
                # an extension: its rows can always be put in canonical order.
                tail = small_clique(head, k - len(rows), deadline)
                return None if tail is None else rows + tail
            # Overflow is NOT a reason to prune or discard later candidates.
            stream = chain(head, stream)

        for row in stream:
            check(deadline)
            cursor.append(0)
            result = visit(rows + (row,))
            if result is not None:
                return result
            # Only advance after excluding the entire child. A timeout
            # deliberately leaves the exact unfinished frontier intact.
            cursor.pop()
            cursor[-1] += 1
        return None

    return visit((identity, second))


def decode(n, masks):
    rows = []
    for mask in masks:
        check(VERIFY_END)
        row = []
        for i in range(n):
            check(VERIFY_END)
            cell = (mask >> (i * n)) & ((1 << n) - 1)
            if cell == 0 or cell & (cell - 1):
                raise ValueError("invalid input assignment in candidate")
            row.append(cell.bit_length())  # Outputs in the witness are 1-based.
        rows.append(row)
    return {"n": n, "rows": rows}


def verify(witness):
    # Independent definition-level check on the actual lists to be printed.
    # Strict reading: exactly one common input for each distinct pair, and
    # strict excess over the bound; neither inverse closure nor any other
    # algebraic structure is part of the conjecture.
    n, rows = witness["n"], witness["rows"]
    if type(n) is not int or n < 3 or 4 * len(rows) <= n * n + 8:
        raise ValueError("candidate is outside the domain or below threshold")
    for i, row in enumerate(rows):
        check(VERIFY_END)
        if len(row) != n:
            raise ValueError("wrong permutation length")
        seen = set()
        for value in row:
            check(VERIFY_END)
            if type(value) is not int or not 1 <= value <= n or value in seen:
                raise ValueError("candidate row is not a permutation")
            seen.add(value)
        for j in range(i):
            check(VERIFY_END)
            agreements = 0
            for col in range(n):
                check(VERIFY_END)
                if row[col] == rows[j][col]:
                    agreements += 1
            if agreements != 1:  # Also rejects duplicate rows since n >= 3.
                raise ValueError("candidate pair does not agree exactly once")


def run(records):
    # Smallest new degree first. There are respectively 8, 12, 14 seed
    # shapes. Slices prevent one difficult root from consuming the search.
    for n, seconds_per_root in ((10, 54), (11, 22), (12, 12)):
        check(VERIFY_END)
        # Any larger refuting set has a subset of this exact size.
        k = n * n // 4 + 3
        for shape in cycle_shapes(n - 1):
            now = time.monotonic()
            if now >= SEARCH_END:
                return None
            deadline = min(SEARCH_END, now + seconds_per_root)
            label = "{}/{}({})".format(n, k, "+".join(map(str, shape)))
            cursor = [0]
            records.append((label, cursor))
            try:
                masks = search_root(n, k, shape, deadline, cursor)
            except BudgetExpired:
                continue
            if masks is not None:
                witness = decode(n, masks)
                verify(witness)
                return witness
            cursor.clear()  # The entire normalized root was excluded.
    return None


def main():
    records = []
    try:
        witness = run(records)
        if witness is None:
            status = "none_found"
            note = "No counterexample was found in the reported search."
        else:
            status = "counterexample"
            note = "The displayed family was independently verified from the definition."
    except Exception as exc:
        status, witness = "error", None
        note = "Search or verification failed ({}: {}).".format(
            type(exc).__name__, exc)

    checked = (
        "n/target(nontrivial cycles of second seed)=coverage; 'all' means "
        "the root was exhausted; otherwise the comma-separated DFS cursor "
        "counts fully excluded initial child subtrees at each successive "
        "level, descending into the next child in this script's order. "
        "No unfinished clique subproblem is counted. " +
        "; ".join(label + "=" + (",".join(map(str, cur)) if cur else "all")
                  for label, cur in records)
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
