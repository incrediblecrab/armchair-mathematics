```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 885

import json
from functools import lru_cache


class Deadline(Exception):
    pass


def check_time(end):
    if monotonic() >= end:
        raise Deadline


class Space:
    # A face is a vertex bitmask f; bit f of k records whether f belongs to K.
    def __init__(self, m):
        self.m = m
        self.full = (1 << (1 << m)) - 1
        self.axes = []
        for i in range(m):
            b = 1 << i
            # Bit f of high is set exactly when f contains vertex i+1.
            high = (self.full // ((1 << b) + 1)) << b
            self.axes.append((b, high))

    @lru_cache(maxsize=32768)
    def successor(self, k):
        # k+1 keeps the high bits, sets the lowest missing bit, and clears
        # everything below it. Downward closure restores only forced lower
        # bits, so this is the least ideal strictly above k in integer order.
        # For k == full the result is an out-of-range sentinel.
        z = k + 1
        for b, high in self.axes:
            z |= (z & high) >> b
        return z

    @lru_cache(maxsize=16384)
    def maximal_faces(self, k):
        tops = k
        for b, high in self.axes:
            tops &= ~((k & high) >> b)
        return tops

    @lru_cache(maxsize=128)
    def cofaces(self, f):
        u = self.full
        for b, high in self.axes:
            if f & b:
                u &= high
        return u

    @lru_cache(maxsize=65536)
    def collapses(self, k, d):
        check_time(SEARCH_END)
        if not k:
            return True
        tops = self.maximal_faces(k)
        if (tops & (tops - 1)) == 0:
            return True  # The empty face deletes the unique facet and all faces.
        if d == 0:
            return False

        remaining = k & ~1  # The empty face is not free with multiple facets.
        while remaining:
            check_time(SEARCH_END)
            bit = remaining & -remaining
            remaining ^= bit
            f = bit.bit_length() - 1
            if bin(f).count("1") > d:
                continue
            u = self.cofaces(f)
            containing = tops & u
            if containing and (containing & (containing - 1)) == 0:
                if self.collapses(k & ~u, d):
                    return True
        return False

    @lru_cache(maxsize=32768)
    def number(self, k):
        for d in range(self.m + 1):
            check_time(SEARCH_END)
            if self.collapses(k, d):
                return d
        raise ArithmeticError("even deleting maximal faces failed")


def verify(m, x, y, claimed):
    # Independent implementation: actual sets of vertices, inclusion tests
    # for maximality, and literal removal of every face containing the move.
    def guarded(items):
        for item in items:
            check_time(VERIFY_END)
            yield item

    def unpack(k):
        family = frozenset(
            frozenset(i + 1 for i in range(m) if f & (1 << i))
            for f in guarded(range(1 << m))
            if k & (1 << f)
        )
        if frozenset() not in family or any(
            s.difference((i,)) not in family for s in guarded(family) for i in s
        ):
            raise ValueError("candidate is not a nonempty simplicial complex")
        return family

    def facets(family):
        return [s for s in guarded(family) if not any(s < t for t in guarded(family))]

    @lru_cache(maxsize=2048)
    def possible(family, d):
        check_time(VERIFY_END)
        if not family:
            return True
        tops = facets(family)
        for s in guarded(sorted(family, key=len)):
            if len(s) > d:
                break
            if sum(s <= t for t in guarded(tops)) == 1:
                rest = frozenset(t for t in guarded(family) if not s <= t)
                if possible(rest, d):
                    return True
        return False

    def exact(family):
        for d in guarded(range(m + 1)):
            if possible(family, d):
                return d
        raise ArithmeticError("independent computation found no collapse bound")

    a, b = unpack(x), unpack(y)
    values = (exact(a), exact(b), exact(a & b))
    if values != claimed or values[2] <= values[0] + values[1]:
        raise ArithmeticError(
            "independent values {} did not certify search values {}".format(values, claimed)
        )
    return {
        "ground_set": list(range(1, m + 1)),
        "X_facets": sorted(sorted(s) for s in facets(a)),
        "Y_facets": sorted(sorted(s) for s in facets(b)),
        "C_X": values[0],
        "C_Y": values[1],
        "C_intersection": values[2],
    }


def search():
    done = m = -1
    last = None
    verifying = False

    def result(status, note, witness=None):
        parts = []
        if done >= 0:
            parts.append("all unordered pairs on [m] for every 0 <= m <= {}".format(done))
        if m > done and last is not None:
            parts.append(
                "on [{}], all unordered pairs with codes x >= y and "
                "(x,y) lexicographically <= ({},{}), where "
                "code(K) = sum(2^f for faces F in K), f = sum(2^(i-1) for i in F)"
                .format(m, last[0], last[1])
            )
        return {
            "status": status,
            "checked": "; ".join(parts) or "no completed pairs",
            "witness": witness,
            "note": note,
        }

    try:
        # No enumeration range was reported. Exhaust the small grounds first,
        # then continue into m=6. Strictly, the ground may be empty, vertices
        # may be unused, and {empty face} is allowed but the void family is not.
        for m in range(7):
            last = None
            check_time(SEARCH_END)
            space = Space(m)
            if m == 0:
                x = 1
            else:
                # The initial square of pairs in this ordering has vertex m
                # unused in both factors: the face masks and moves are exactly
                # those already checked on [m-1].
                previous_full = (1 << (1 << (m - 1))) - 1
                last = (previous_full, previous_full)
                x = space.successor(previous_full)

            while x <= space.full:
                check_time(SEARCH_END)
                cx = space.number(x)
                y = 1
                while y <= x:  # Swapping the two factors changes neither side.
                    check_time(SEARCH_END)
                    cy = space.number(y)
                    ci = space.number(x & y)
                    if ci > cx + cy:
                        verifying = True
                        witness = verify(m, x, y, (cx, cy, ci))
                        last = (x, y)
                        return result(
                            "counterexample",
                            "Independent exhaustive legal-move search verified the strict inequality.",
                            witness,
                        )
                    last = (x, y)
                    y = space.successor(y)
                x = space.successor(x)
            done = m
        return result("none_found", "No pair in the completed range violated subadditivity.")
    except Deadline:
        if verifying:
            return result("error", "A candidate could not be independently certified before the deadline.")
        return result("none_found", "The search deadline was reached without a violation in the covered range.")
    except Exception as exc:
        return result("error", "Computation failed with {}: {}.".format(type(exc).__name__, exc))


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
