```python
import time

DEADLINE = time.monotonic() + 870  # Leave time for unwinding and final JSON.

import json
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod


J = 8
TARGET = tuple(prod(range(1, 2 * j, 2)) for j in range(J + 1))
CACHE_LIMIT = 8192


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


# Strict reading: a uniform rule must select a representative, and the SAME
# representative must work for every j >= 1. We seek only a sufficient
# refutation: one admissible pair for which every permutation fails. Passing
# finite tests proves neither the infinite sequence nor uniformity.
#
# A prescribed block is a chain of positions in increasing order of value.
# Its unions with the other prescribed chains impose exactly the required
# comparisons: a linear extension assigns values 1,...,N in extension order.
# Other occurrences are unrestricted. For j=1 the count is always one.
#
# Since K>2m, only adjacent chains intersect. If prefix and suffix have
# different order types, the first join is contradictory. Otherwise it glues
# the i-th smallest suffix rank to the i-th smallest prefix rank, regardless
# of their common order type. Thus the ordered pair of disjoint rank sets
# (P,S) determines ALL counts: any ordering of the middle, and any common
# ordering of the ends, gives the same glued chains up to position renaming.


class Sweep:
    def __init__(self, mode, m, k):
        if not (m > 2 and k > 2 * m):
            raise ValueError("inadmissible search pair")
        self.mode, self.m, self.k = mode, m, k
        self.total = comb(k, m) * comb(k - m, m)
        self.tested = [0] * (J + 1)
        self.failed = [0] * (J + 1)

    def record(self, j, count, goal):
        self.tested[j] += 1
        if count == goal:
            return True
        self.failed[j] += 1
        return False

    def survivors(self):
        left = self.total
        for j in range(2, J + 1):
            if self.tested[j] != left:
                raise ArithmeticError("incomplete elimination sweep")
            left -= self.failed[j]
        return left


def glued_count(k, link, j):
    # A state packs the number of consumed ranks in each of the j chains.
    # A glued vertex must be the next rank in BOTH incident chains. Only
    # its left chain initiates the move, so an extension is counted once.
    width = k.bit_length()
    mask = (1 << width) - 1
    shifts = range(0, j * width, width)
    last = (j - 1) * width
    end = sum(k << shift for shift in shifts)

    @lru_cache(maxsize=CACHE_LIMIT)
    def ways(state):
        tick()
        if state == end:
            return 1
        total = 0
        for shift in shifts:  # At most eight heads.
            rank = (state >> shift) & mask
            if rank == k:
                continue
            partner = link[rank]
            if partner == -1 and shift != 0:
                continue  # Prefix vertex owned by the previous chain.
            step = 1 << shift
            if partner >= 0 and shift != last:
                right = shift + width
                if ((state >> right) & mask) != partner:
                    continue
                step += 1 << right
            total += ways(state + step)
        return total

    try:
        return ways(0)
    finally:
        ways.cache_clear()


def search(row):
    m, k = row.m, row.k
    ranks = tuple(range(1, k + 1))
    gaps = range(k - m + 1)
    weave = [[comb(a + b, a) for b in gaps] for a in gaps]
    sentinel = (k + 1,)

    for p in combinations(ranks, m):
        tick()
        available = tuple(v for v in ranks if v not in p)
        pgaps = tuple(b - a - 1 for a, b in zip((0,) + p, p + sentinel))
        for s in combinations(available, m):
            tick()
            # At j=2 each shared vertex separates two gaps. Inside each
            # gap the two private chains can be interleaved independently.
            count, previous = 1, 0
            for a, v in zip(pgaps, s + sentinel):
                count *= weave[a][v - previous - 1]
                previous = v
            if not row.record(2, count, TARGET[2]):
                continue

            link = [-2] * k  # Private middle ranks.
            for a, b in zip(p, s):
                link[a - 1] = -1
                link[b - 1] = a - 1
            for j in range(3, J + 1):
                tick()
                if not row.record(j, glued_count(k, link, j), TARGET[j]):
                    break


def definition_count(pi, m, j):
    # Independent verifier: use physical positions and all pairwise
    # comparisons from the actual windows, not gaps, rank links or heads.
    k = len(pi)
    stride = k - m
    n = k + (j - 1) * stride
    smaller = [0] * n
    for t in range(j):
        tick()
        start = t * stride
        for a in range(k):
            for b in range(a + 1, k):
                x, y = start + a, start + b
                if pi[a] < pi[b]:
                    smaller[y] |= 1 << x
                else:
                    smaller[x] |= 1 << y

    @lru_cache(maxsize=CACHE_LIMIT)
    def assign(remaining):
        tick()
        if not remaining:
            return 1
        total = 0
        choices = remaining
        while choices:
            tick()
            bit = choices & -choices
            choices -= bit
            # Place the next smallest unused value at this position.
            if not (smaller[bit.bit_length() - 1] & remaining):
                total += assign(remaining ^ bit)
        return total

    try:
        return assign((1 << n) - 1)
    finally:
        assign.cache_clear()


def verify(row):
    # Independently enumerate by union first, then split it into the ends.
    m, k = row.m, row.k
    ranks = tuple(range(1, k + 1))
    for union in combinations(ranks, 2 * m):
        tick()
        middle = tuple(v for v in ranks if v not in union)
        for prefix in combinations(union, m):
            tick()
            pi = prefix + middle + tuple(v for v in union if v not in prefix)
            goal = 1
            for j in range(2, J + 1):
                tick()
                goal *= 2 * j - 1
                if not row.record(j, definition_count(pi, m, j), goal):
                    break


def certificate(row):
    m, k = row.m, row.k
    multiplicity = factorial(m) * factorial(k - 2 * m)
    incompatible = factorial(k) - multiplicity * row.total
    left = row.total
    table = []
    for j in range(2, J + 1):
        lost = row.failed[j]
        left -= lost
        table.append({
            "j": j,
            "required": TARGET[j],
            "representatives_first_failing": lost,
            "representatives_remaining": left,
            "permutations_first_failing": (
                lost * multiplicity + (incompatible if j == 2 else 0)
            ),
            "permutations_remaining": left * multiplicity,
        })
    return {
        "m": m,
        "K": k,
        "representatives": "Increasing P, sorted unused middle, increasing S; "
                           "all ordered disjoint m-subsets P,S of 1,...,K.",
        "representative_count": row.total,
        "compatible_permutations_per_representative": multiplicity,
        "incompatible_permutations_failing_at_j2": incompatible,
        "elimination_table": table,
    }


def coverage(rows):
    entries = []
    for r in rows:  # At most 24 search entries and one verification entry.
        fields = ",".join(f"{r.tested[j]}/{r.failed[j]}" for j in range(2, J + 1))
        entries.append(f"{r.mode}({r.m},{r.k},{r.total})=[{fields}]")
    return (
        "j=1 is automatic; incompatible end orders fail at j=2. "
        "Each entry gives (m,K,number of canonical representatives), followed "
        "by tested/first-failed for j=2,...,8. At each j the tested set is "
        "the first indicated number among survivors of earlier j, in "
        "lexicographic order of sorted (P,S) for search S or sorted "
        "(union,P) for verification V. "
        + "; ".join(entries)
    )


def main():
    rows = []
    status, witness = "none_found", None
    note = "Survival through j=8 does not establish the infinite sequence or a uniform construction."
    try:
        # Cheapest exhaustive j=2 sweeps first, including lengths 13..15
        # beyond the reported dataset. Only this small list of sizes is sorted.
        cases = sorted(
            (comb(k, m) * comb(k - m, m), m, k)
            for m in range(3, 7) for k in range(2 * m + 1, 16)
        )
        for _, m, k in cases:
            tick()
            primary = Sweep("S", m, k)
            rows.append(primary)
            search(primary)
            if primary.survivors() != 0:
                continue

            independent = Sweep("V", m, k)
            rows.append(independent)
            verify(independent)
            if independent.survivors() != 0 or independent.failed != primary.failed:
                raise ArithmeticError("independent elimination disagrees")
            witness = certificate(independent)
            status = "counterexample"
            note = "Every permutation at this admissible pair fails a required count, as independently verified."
            break
    except TimeUp:
        note = "The wall-time cutoff was reached without an independently verified refutation."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    print(json.dumps({
        "status": status, "checked": coverage(rows), "witness": witness, "note": note
    }))


if __name__ == "__main__":
    main()
```
