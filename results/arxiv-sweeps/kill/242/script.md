```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 890

import json
from functools import lru_cache
from itertools import combinations
from math import comb


class SearchExpired(Exception):
    pass


def poll():
    if time.monotonic() >= SEARCH_END:
        raise SearchExpired


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def search(n, r, stats):
    # A longer violation has a violating prefix of length 2^r+1.
    # Translate its first vertex to zero. Every other vertex and every
    # witness except the first then has weight <= r.
    target = 1 << r  # Number of nonzero vertices needed.
    sizes = tuple(comb(n, t) for t in range(r + 1))
    m = sum(sizes)
    bits = tuple(1 << j for j in range(n))

    # Index the weight-<=r ball by weight, then lexicographic coordinate
    # tuple. Never index a bitmap by an n-bit string's numerical value.
    # For the scheduled radii m is O(n^4), and never exceeds 82,993.
    @lru_cache(maxsize=1024)
    def point(index):
        for t, size in enumerate(sizes):
            poll()
            if index < size:
                break
            index -= size
        else:
            raise ValueError("invalid ball index")

        x = 0
        for j in range(n):
            poll()
            if t == 0:
                break
            block = comb(n - j - 1, t - 1)
            if index < block:
                x |= bits[j]
                t -= 1
            else:
                index -= block
        return x

    @lru_cache(maxsize=512)
    def far(index):
        x = point(index)
        buf = bytearray((m + 7) // 8)
        j = 0
        for t in range(r + 1):
            poll()
            for parts in combinations(bits, t):
                poll()
                if popcount(x ^ sum(parts)) > r:
                    buf[j >> 3] |= 1 << (j & 7)
                j += 1
        return int.from_bytes(buf, "little")

    def first_point(bitmap):
        return point((bitmap & -bitmap).bit_length() - 1)

    def refine(groups, x):
        # Coordinates in a group agree on every previously enumerated row.
        # In a lexicographically least sorted family under coordinate
        # permutations, x uses an initial segment of each such group:
        # otherwise a swap fixes the earlier rows and makes x earlier.
        out = []
        for g in groups:
            poll()
            on = g & x
            off = g ^ on
            if off and on >= (off & -off):
                return None
            if on & (on - 1):
                out.append(on)
            if off & (off - 1):
                out.append(off)
        return tuple(out)

    def peel(rows):
        # Sorting vertices for enumeration does NOT prescribe their order
        # in the conjecture. A possible last vertex has a far witness that
        # is close to every remaining vertex. Any such deletion is safe:
        # restricting a feasible order to a subset preserves feasibility,
        # and the deleted vertex can be appended with its private witness.
        live = list(rows)
        backwards = []
        while live:
            poll()
            prefix = [0]
            for _, f in live:
                poll()
                prefix.append(prefix[-1] | f)
            suffix = 0
            for i in range(len(live) - 1, -1, -1):
                poll()
                x, f = live[i]
                private = f & ~(prefix[i] | suffix)
                if private:
                    backwards.append((x, first_point(private)))
                    del live[i]
                    break
                suffix |= f
            else:
                return None
        return tuple(reversed(backwards))

    def visit(pool, groups, rows, order, used_far):
        need = target - len(rows)
        count = popcount(pool)
        while count >= need:
            poll()
            bit = pool & -pool
            pool ^= bit
            count -= 1
            index = bit.bit_length() - 1
            x = point(index)
            next_groups = refine(groups, x)
            if next_groups is None:
                continue

            f = far(index)
            rest = pool & ~f  # Later enumerated vertices must be close to x.
            if popcount(rest) < need - 1:
                continue

            next_rows = rows + ((x, f),)
            private = f & ~used_far
            if private:
                next_order = order + ((x, first_point(private)),)
            else:
                next_order = peel(next_rows)
            stats[0] += 1
            if need == 1:
                stats[1] += 1
            if next_order is None:
                continue  # An infeasible subset cannot have a feasible superset.
            if need == 1:
                # The first witness is unrestricted except at its own vertex.
                return ((0, (1 << n) - 1),) + next_order

            found = visit(rest, next_groups, next_rows, next_order, used_far | f)
            if found is not None:
                return found
        return None

    try:
        # Distinctness of vertices follows from the hypotheses: a later
        # witness cannot be both close to and far from the same vertex.
        return visit((1 << m) - 2, ((1 << n) - 1,), (), (), 0)
    finally:
        far.cache_clear()
        point.cache_clear()


def verify(obj):
    # Independent check on the actual output strings, not the search masks,
    # ball indices, sorting, or peeling certificates.
    def guard():
        if time.monotonic() >= VERIFY_END:
            raise RuntimeError("independent verification timed out")

    def distance(a, b):
        d = 0
        for x, y in zip(a, b):
            guard()
            if x != y:
                d += 1
        return d

    n, r, k = obj["n"], obj["r"], obj["k"]
    v, w = obj["v"], obj["w"]
    if not all(type(x) is int for x in (n, r, k)):
        raise ValueError("noninteger parameter")
    if not (n > r >= 1 and k >= 1 and k > (1 << r)):
        raise ValueError("parameters do not refute the bound")
    for seq in (v, w):
        guard()
        if len(seq) != k:
            raise ValueError("wrong sequence length")
        for s in seq:
            guard()
            if type(s) is not str or len(s) != n:
                raise ValueError("invalid string length or type")
            for c in s:
                guard()
                if c not in "01":
                    raise ValueError("nonbinary coordinate")

    # Strict reading: j < i only for off-diagonal witness constraints;
    # neither witness-witness nor witness-to-later-vertex closeness is tested.
    for i in range(k):
        guard()
        if distance(w[i], v[i]) < r + 1:
            raise ValueError("own witness is too close")
        for j in range(k):
            guard()
            if distance(v[i], v[j]) > r:
                raise ValueError("vertices are too far apart")
            if j < i and distance(w[i], v[j]) > r:
                raise ValueError("witness is too far from an earlier vertex")


def main():
    completed = {}
    current = None
    stats = [0, 0]

    def result(status, witness, note):
        ranges = "; ".join(
            "r={}, n={}..{}".format(r, r + 2, last)
            for r, last in sorted(completed.items())
        )
        checked = "Exhausted at k=2^r+1: " + (ranges or "no full case")
        if current is not None:
            r, n = current
            checked += (
                "; partial r={}, n={}, k={}: first {} vertex-set orderability "
                "decisions in deterministic DFS order, {} at target size"
            ).format(r, n, (1 << r) + 1, stats[0], stats[1])
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # Skip the reported ranges; try smaller target length first, then
        # smaller ambient dimension, starting with (r,n)=(3,5),(3,6),(3,7).
        for r in (3, 4):
            poll()
            k = (1 << r) + 1
            # A maximum-weight vertex of weight a shares all but <= floor(r/2)
            # coordinates of any other vertex's support: for weight b <= a,
            # distance = a-b+2*(number outside its support). Thus all vertices
            # use <= r+(k-2)*floor(r/2) coordinates. Each nonfirst witness
            # needs <= r spare coordinates, reusable independently; the first
            # witness can be replaced. No larger dimension is needed.
            nmax = 2 * r + (k - 2) * (r // 2)
            for n in range(r + 2, nmax + 1):
                poll()
                current = (r, n)
                stats = [0, 0]
                pairs = search(n, r, stats)
                if pairs is not None:
                    fmt = "0{}b".format(n)
                    obj = dict(n=n, r=r, k=k,
                               v=[format(x, fmt) for x, _ in pairs],
                               w=[format(y, fmt) for _, y in pairs])
                    verify(obj)
                    return result("counterexample", obj,
                                  "The ordered strings independently satisfy every hypothesis and violate the bound.")
                completed[r] = n
                current = None
        return result("none_found", None,
                      "No counterexample exists in the exhausted ranges.")
    except SearchExpired:
        return result("none_found", None,
                      "The wall-time guard stopped the search without a counterexample.")
    except Exception as exc:
        return result("error", None,
                      "Search or verification failed with {}: {}.".format(type(exc).__name__, exc))


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
