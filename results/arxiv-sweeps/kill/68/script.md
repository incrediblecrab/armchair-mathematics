```python
import time

# The clock controls stopping only, never a mathematical decision.
DEADLINE = time.monotonic() + 875

import json
from functools import lru_cache
from itertools import combinations


MAX_N = 31
MAX_RANGES_PER_BLOCK_COUNT = 32
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


# Strict reading: a sublattice need not contain the ambient bottom or top,
# and its size is its number of distinct members, not its height.
#
# For odd n=2h-1, a successful colouring has h sets of each colour on
# EVERY maximal chain: otherwise a one-colour subchain already exceeds h.
# An adjacent swap in a permutation changes just one member of its chain,
# so the old and new members have the same colour. Any two equal-sized
# sets differing by one exchange can occur in such a swap (put their
# intersection first). Exchanges connect the whole rank. Thus it suffices
# to test balanced rank colourings; interchanging the colours is harmless.


def shift(j):
    return j * (j - 1) // 2


def search_colour(ranks):
    h = len(ranks)
    allowed = frozenset(ranks)

    # Completeness of the generator:
    # Remove the coordinates fixed at bottom or outside top. Group the
    # others into blocks with identical membership across the family.
    # Say i precedes j if containing j implies containing i. On blocks
    # this is a partial order, and the family consists of ALL its ideals:
    # intersecting the members containing j gives its principal ideal;
    # unions of these give every nonempty ideal, and bottom is present.
    #
    # Take the blocks in a linear extension. On appending a block, its
    # strict predecessors form an old ideal req. Precisely the old ideals
    # containing req can also occur with the new block added. The prefix
    # tops belong to the family, so their successive rank differences
    # enumerate all possible positive block sizes. Coordinate names do
    # not matter for a rank colouring.
    def grow(at, m, code, family):
        tick()
        if len(family) > h:
            return m, code
        if (len(family) << (h - 1 - at)) <= h:
            return None  # Each remaining block can at most double the size.

        bit = 1 << m
        for nxt in range(at + 1, h):
            tick()
            weight = ranks[nxt] - ranks[at]
            for req, _ in family:
                tick()
                added = []
                for mask, rank in family:
                    tick()
                    if (mask & req) == req:
                        if rank + weight not in allowed:
                            break
                        added.append((mask | bit, rank + weight))
                else:
                    hit = grow(nxt, m + 1, code | (req << shift(m)),
                               family + added)
                    if hit is not None:
                        return hit
        return None

    for at, bottom in enumerate(ranks):
        tick()
        hit = grow(at, 0, 0, [(0, bottom)])
        if hit is not None:
            return hit
    return None


def obstruction(red, blue):
    # Cheap full-chain test first: make adjacent equal-weight blocks
    # incomparable. This adds one ideal without adding a new rank.
    for ranks in (red, blue):
        m = len(ranks) - 1
        for j in range(1, m):
            tick()
            if ranks[j] - ranks[j - 1] == ranks[j + 1] - ranks[j]:
                chain_code = (1 << shift(m)) - 1
                return m, chain_code ^ (1 << (shift(j) + j - 1))

    for ranks in (red, blue):
        tick()
        hit = search_colour(ranks)
        if hit is not None:
            return hit
    return None


def remember(book, m, code):
    # Store reusable unweighted templates, not a row per colouring. At
    # the fixed cap, widen one interval: extra candidate templates are
    # harmless because the verifier requires an actual closed family.
    spans = book.setdefault(m, [])
    for lo, hi in spans:
        tick()
        if lo <= code <= hi:
            return
    if len(spans) < MAX_RANGES_PER_BLOCK_COUNT:
        spans.append((code, code))
    else:
        lo, hi = spans[-1]
        spans[-1] = (min(lo, code), max(hi, code))


@lru_cache(maxsize=128)
def decode(m, code, h):
    # Independent decoder, not the recursive extension used in the search.
    pred = tuple((code >> shift(j)) & ((1 << j) - 1) for j in range(m))
    masks = []
    for u in range(1 << m):
        tick()
        bits = u
        while bits:
            tick()
            bit = bits & -bits
            if pred[bit.bit_length() - 1] & ~u:
                break
            bits ^= bit
        else:
            masks.append(u)
            if len(masks) > 2 * h:
                return ()  # A first crossing in the search is at most 2h.
    return tuple(masks) if len(masks) > h else ()


def verifies_embedding(n, h, ends, masks, colour):
    prefix = tuple((1 << r) - 1 for r in ends)
    blocks = tuple(a ^ b for a, b in zip(prefix, prefix[1:]))
    actual = set()
    for u in masks:
        tick()
        s = prefix[0]
        while u:
            tick()
            bit = u & -u
            s |= blocks[bit.bit_length() - 1]
            u ^= bit
        if not (0 <= s < (1 << n)) or popcount(s) not in colour:
            return False
        actual.add(s)

    if len(actual) <= h:
        return False
    for s in actual:
        tick()
        for t in actual:
            tick()
            if (s & t) not in actual or (s | t) not in actual:
                return False
    return True


def verifies_code(n, red, blue, m, code):
    h = (n + 1) // 2
    masks = decode(m, code, h)
    if masks:
        for colour in (red, blue):
            for ends in combinations(colour, m + 1):
                tick()
                if verifies_embedding(n, h, ends, masks, colour):
                    return True
    return False


def independently_covered(n, red, blue, book):
    widened = False
    for m in sorted(book, reverse=True):
        tick()
        for lo, hi in book[m]:
            tick()
            if lo != hi:
                widened = True
            elif verifies_code(n, red, blue, m, lo):
                return True

    if widened:
        # Avoid scanning a potentially huge widened interval. The search
        # supplies only an untrusted code hint; the interval, embedding,
        # colour, cardinality, and both closure operations are checked.
        hint = obstruction(red, blue) if 0 in red else obstruction(blue, red)
        if hint is not None:
            m, code = hint
            for lo, hi in book.get(m, ()):
                tick()
                if lo <= code <= hi:
                    return verifies_code(n, red, blue, m, code)
    return False


def main():
    feasible = []
    active = None
    killed = verified = 0
    status, witness = "none_found", None
    note = "The scheduled odd sizes were exhausted without a counterexample."

    try:
        for n in range(1, MAX_N + 1, 2):
            active, killed, verified = n, 0, 0
            tick()
            h = (n + 1) // 2
            universe = range(n + 1)
            book = {}
            for rest in combinations(range(1, n + 1), h - 1):
                tick()
                red = (0,) + rest
                blue = tuple(r for r in universe if r not in red)
                hit = obstruction(red, blue)
                if hit is None:
                    feasible.append((n, killed, red))
                    active = None
                    break
                remember(book, *hit)
                killed += 1
            else:
                # Replay over ALL balanced allocations, including both
                # colour orientations, with direct tests on subsets of [n].
                for red in combinations(universe, h):
                    tick()
                    blue = tuple(r for r in universe if r not in red)
                    if not independently_covered(n, red, blue, book):
                        raise ArithmeticError("obstruction cover failed replay")
                    verified += 1

                witness = {
                    "n": n,
                    "h": h,
                    "code_ranges_by_block_count": book,
                    "decoding": (
                        "For each block count m and code in its inclusive ranges, "
                        "choose 0<=r[0]<...<r[m]<=n. Start every member with "
                        "{1,...,r[0]}. Block j is {r[j]+1,...,r[j+1]} for "
                        "0<=j<m. For each 0<=u<2^m add one member containing "
                        "exactly the additional blocks indexed by set bits of u, "
                        "provided that for every such bit j, u contains all bits "
                        "of (code >> (j*(j-1)//2)) & ((1<<j)-1). Use families "
                        "of size h+1 through 2h. These templates cover every "
                        "balanced rank allocation in at least one colour."
                    ),
                }
                status = "counterexample"
                note = ("Every balanced rank colouring has a verified oversized "
                        "monochromatic sublattice, and every other colouring "
                        "has an oversized monochromatic chain.")
                break
    except TimeUp:
        note = "The wall-time guard stopped the computation without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Computation aborted on {}: {}.".format(type(exc).__name__, exc)

    checked = (
        "Odd n ascending; normalized allocations have rank 0 red and the "
        "other h-1 red ranks in lexicographic combination order from 1..n. "
        "Completed feasible entries (n, number of initial allocations ruled "
        "out, successful red ranks): " + repr(feasible) + ". "
        "Each such n>=3 also certifies n-1 by restriction with the same bound."
    )
    if active is not None:
        checked += (
            " At n={}, {} initial normalized allocations ruled out; direct "
            "cover replay completed for the first {} h-red-rank combinations "
            "in lexicographic order from 0..n.".format(active, killed, verified)
        )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
