```python
from time import monotonic

START = monotonic()
DEADLINE = START + 890  # Leave time for unwinding and the final JSON line.

import sys
sys.dont_write_bytecode = True

import json
from fractions import Fraction
from functools import lru_cache


LIMIT = 9
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


def vertices(mask):
    while mask:
        tick()
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


# The canonical word is the greatest lower-triangle bit string over all
# vertex orders, reading rows in order and each row from oldest vertex to
# newest. Its prefixes ending at row boundaries are themselves canonical:
# improving such a prefix would improve the whole word.
WIDTH = LIMIT + 1
GUARD = 1 << LIMIT


@lru_cache(maxsize=128)
def spread(mask):
    """Put bit v at the bottom of lane v in a packed integer."""
    if not mask:
        return 0
    bit = mask & -mask
    return (1 << (WIDTH * (bit.bit_length() - 1))) | spread(mask ^ bit)


def canonical(adj, rows):
    n = len(adj)
    if n < 2:
        return True

    units = ((1 << (WIDTH * n)) - 1) // ((1 << WIDTH) - 1)
    bias = tuple((GUARD - row) * units for row in rows)
    columns = tuple(spread(mask) for mask in adj)
    opened, closed = {}, {}
    for v, mask in enumerate(adj):
        flag = GUARD << (WIDTH * v)
        opened[mask] = opened.get(mask, 0) | flag
        key = mask | (1 << v)
        closed[key] = closed.get(key, 0) | flag
    twins = tuple(opened[m] | closed[m | (1 << v)] for v, m in enumerate(adj))

    def beats(k, signatures, left):
        # Lane v contains v's adjacency bits to the ordered prefix. Adding
        # GUARD - row sets its guard bit iff the signature is >= row.
        # Subtracting one per lane changes this to > row, without borrowing.
        z = signatures + bias[k]
        if (z - units) & left:
            return True
        if k + 1 == n:
            return False
        tied = z & left
        while tied:
            tick()
            flag = tied & -tied
            v = (flag.bit_length() - 1) // WIDTH
            tied &= ~twins[v]  # Swapping two unused twins fixes the prefix.
            if beats(k + 1, (signatures << 1) | columns[v], left ^ flag):
                return True
        return False

    return not beats(0, 0, GUARD * units)


def graphs(n):
    def extend(adj, rows, word, clique):
        tick()
        k = len(adj)
        if k == n:
            yield adj, word, clique
            return
        # Swapping the newest two vertices must not improve the prior row.
        limit = 2 * rows[-1] + 1 if rows else 0
        for row in range(limit + 1):
            tick()
            # New vertex is bit 0; existing vertices shift one place up.
            child = (row << 1,) + tuple(
                (m << 1) | ((row >> v) & 1) for v, m in enumerate(adj)
            )
            new_rows = rows + (row,)
            if canonical(child, new_rows):
                # Any h-clique can be placed first, giving all-one initial
                # rows. Thus the initial clique in the greatest word is maximum.
                grows = clique == k and row == (1 << k) - 1
                yield from extend(child, new_rows, (word << k) | row, clique + grows)

    yield from extend((), (), 0, 0)


def chromatic(adj, clique):
    n = len(adj)
    for k in range(clique, n):
        tick()
        # A coloring can rename the colors of the initial clique this way.
        classes = [1 << (n - 1 - i) for i in range(clique)] + [0] * (k - clique)

        def paint(v):
            tick()
            if v < 0:
                return True
            for i, old in enumerate(classes):
                if not (adj[v] & old):
                    classes[i] = old | (1 << v)
                    if paint(v - 1):
                        return True
                    classes[i] = old
                    if not old:
                        break  # Unused colors are interchangeable.
            return False

        if paint(n - clique - 1):
            return k
    return n


def dominating_length(adj, clique):
    n = len(adj)
    # Singleton branch sets form a clique; every other set costs >=2 vertices.
    upper = (n + clique) // 2
    if upper == clique:
        return clique

    @lru_cache(maxsize=384)
    def possible(mask, k):
        tick()
        size = popcount(mask)
        if size < k or 2 * k > size + clique:
            return False
        if k == 1:
            return True
        if k == 2:
            return any(adj[v] & mask for v in vertices(mask))
        if size == k:
            return all(not (mask & ~(adj[v] | (1 << v))) for v in vertices(mask))

        r = k - 1
        # Leave enough vertices for r later sets, at most clique of them singletons.
        max_first = size - max(r, 2 * r - clique)
        available = mask
        while available:
            tick()
            seed = available & -available
            available ^= seed
            v = seed.bit_length() - 1
            if grow(mask, r, seed, adj[v] & mask, available, max_first - 1):
                return True
        return False

    def grow(mask, r, x, boundary, available, fuel):
        # x is connected. Its external neighborhood is exactly the allowed
        # induced graph for the suffix, with no restriction on suffix order.
        if popcount(boundary) >= r and possible(boundary, r):
            return True
        if not fuel or (x | boundary) == mask:
            # In the latter case enlarging x can only shrink its boundary.
            return False
        choices = boundary & available
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            available ^= bit
            # Earlier choices in this loop stay excluded on this branch.
            # Every connected extension uses a first eligible frontier vertex.
            nx = x | bit
            nb = (boundary | adj[bit.bit_length() - 1]) & (mask ^ nx)
            if grow(mask, r, nx, nb, available, fuel - 1):
                return True
        return False

    full = (1 << n) - 1
    d = clique
    while d < upper:
        tick()
        if not possible(full, d + 1):
            break
        d += 1
    possible.cache_clear()
    return d


def verify_record(adj, chi, d):
    """Independent definition-level checks of each new finite record."""
    n = len(adj)
    full = (1 << n) - 1
    for v, m in enumerate(adj):
        tick()
        if m < 0 or m & ~full or m & (1 << v):
            raise ValueError("invalid graph row")
        if any(not (adj[u] & (1 << v)) for u in vertices(m)):
            raise ValueError("asymmetric graph")

    def colorable(k):
        colors = [-1] * n

        def assign(v, used):
            tick()
            if v == n:
                return True
            for c in range(min(used + 1, k)):
                tick()
                if all(colors[u] != c for u in vertices(adj[v] & ((1 << v) - 1))):
                    colors[v] = c
                    if assign(v + 1, max(used, c + 1)):
                        return True
            return False

        return assign(0, 0)

    def connected(x):
        seen = todo = x & -x
        while todo:
            tick()
            bit = todo & -todo
            new = adj[bit.bit_length() - 1] & x & ~seen
            todo = (todo ^ bit) | new
            seen |= new
        return seen == x

    def has_model(t):
        def place(free, blocks):
            tick()
            need = t - len(blocks)
            if not need:
                return True
            if popcount(free) < need:
                return False
            x = free
            while x:
                tick()
                rest = free ^ x
                if popcount(rest) >= need - 1 and connected(x):
                    if all(adj[v] & old for old in blocks for v in vertices(x)):
                        if place(rest, blocks + (x,)):
                            return True
                x = (x - 1) & free
            return False

        return place(full, ())

    if not colorable(chi) or (chi > 0 and colorable(chi - 1)):
        raise ValueError("chromatic number failed direct verification")
    if (d > 0 and not has_model(d)) or has_model(d + 1):
        raise ValueError("dominating length failed direct verification")


def main():
    # Strict quantifiers: C is one unspecified positive constant for ALL
    # finite simple graphs (including disconnected and empty graphs) and
    # ALL integers t >= 1. Truncation of a model shows that the excluded t
    # are precisely t >= d+1. The largest relevant ratio is thus chi/(d+1).
    # No finite record, nor any finite list of records, witnesses unboundedness.
    counts = [0] * (LIMIT + 1)
    expected = (1, 1, 2, 4, 11, 34, 156, 1044, 12346, 274668)
    ranks = {}  # At most (LIMIT+1)^2 numerator/denominator pairs.
    best = None
    record = None
    done, active, last = -1, 0, None
    status = "none_found"
    reason = "The requested orders were exhausted"

    try:
        for active in range(LIMIT + 1):
            last = None
            tick()
            for adj, word, clique in graphs(active):
                tick()
                chi = chromatic(adj, clique)
                d = dominating_length(adj, clique)
                ratio = Fraction(chi, d + 1)
                if best is None or ratio > best:
                    verify_record(adj, chi, d)
                    best, record = ratio, (active, word)
                ranks[ratio] = ranks.get(ratio, 0) + 1
                counts[active] += 1
                last = word
            if counts[active] != expected[active]:
                raise ValueError(f"unlabeled graph count mismatch at order {active}")
            done = active
    except TimeUp:
        reason = "The wall-time budget was reached"
    except Exception as exc:
        status = "error"
        reason = f"{type(exc).__name__}: {exc}"

    checked = (
        f"All unlabeled finite simple graphs of orders 0 through {done}, "
        f"with counts {counts[:done + 1]}"
        if done >= 0 else "No complete order"
    )
    if active > done:
        checked += f"; order {active}: first {counts[active]} canonical words in increasing order"
        if last is not None:
            checked += f", through {hex(last)} inclusive"
    checked += "; word = lexicographically greatest row-major strict lower triangle over all labelings"
    if ranks:
        checked += "; chi/(d+1) frequencies descending: " + ", ".join(
            f"{r}: {ranks[r]}" for r in sorted(ranks, reverse=True)
        )

    if status == "error":
        note = reason + "."
    else:
        peak = "" if record is None else (
            f"; the peak was {best} at order {record[0]}, word {hex(record[1])}"
        )
        note = reason + peak + "; no finite ratio refutes the existence of a universal constant."

    print(json.dumps({"status": status, "checked": checked, "witness": None, "note": note}))


if __name__ == "__main__":
    main()
```
