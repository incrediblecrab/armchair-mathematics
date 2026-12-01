```python
import json
import time
from array import array
from functools import lru_cache
from math import comb, gcd

START = time.monotonic()
SEARCH_END = START + 720       # Reserve time for independent verification.
VERIFY_END = START + 880       # Leave time for cleanup and JSON output.
H, A = 64, 4
STATE_COUNT = comb(H + A, A)   # Includes the empty board.
UNSET = 65535                  # mex <= number of moves <= A * H.


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise TimeoutError


def boards(total, length, lower=1, prefix=()):
    """Stream nondecreasing tuples of this sum and length in lexicographic order."""
    if length == 1:
        if lower <= total <= H:
            yield prefix + (total,)
        return
    lo = max(lower, total - (length - 1) * H)
    hi = min(H, total // length)
    for x in range(lo, hi + 1):
        check_time(SEARCH_END)
        yield from boards(total - x, length - 1, x, prefix + (x,))


def board_gcd(p):
    result = 0
    for x in p:  # At most four entries.
        result = gcd(result, x)
    return result


def rank(p):
    # The zero-based coordinates x+i-1 are strictly increasing. Their
    # combinatorial rank indexes only multisets of this particular length.
    return sum(comb(x + i - 1, i + 1) for i, x in enumerate(p))


def scan():
    divisors = [[] for _ in range(H + 1)]
    for d in range(1, H + 1):
        check_time(SEARCH_END)
        divisors[0].append(d)  # No other heaps: divisibility is vacuous.
        for m in range(d, H + 1, d):
            check_time(SEARCH_END)
            divisors[m].append(d)

    # Exactly STATE_COUNT unsigned shorts, O(H^4) for the fixed arity cap.
    layers = [array("H", [UNSET]) * comb(H + n - 1, n) for n in range(A + 1)]
    layers[0][0] = 0

    def option_mask(p):
        mask = 0
        for i, h in enumerate(p):
            if i and h == p[i - 1]:
                continue  # Selecting either equal copy gives the same options.
            rest = p[:i] + p[i + 1:]
            # Strict reading: d must divide every unselected heap, including
            # any other copy of h, but need not divide the selected heap.
            for d in divisors[board_gcd(rest)]:
                check_time(SEARCH_END)
                if d > h:
                    break
                q = rest if d == h else tuple(sorted(rest + (h - d,)))
                v = layers[len(q)][rank(q)]
                if v == UNSET:
                    raise RuntimeError("encountered an unevaluated successor")
                mask |= 1 << v
        return mask

    for total in range(1, A * H + 1):
        check_time(SEARCH_END)
        for n in range(1, A + 1):
            if not n <= total <= n * H:
                continue
            for p in boards(total, n):
                check_time(SEARCH_END)
                mask = option_mask(p)
                g = ((mask + 1) & ~mask).bit_length() - 1  # First absent bit.
                slot = rank(p)
                if layers[n][slot] != UNSET:
                    raise RuntimeError("duplicate board or rank collision")
                layers[n][slot] = g
                yield p, g, mask


def verify(p, claimed_g, claimed_mask):
    """Use literal moves, a fresh bounded cache, and a set-based mex."""
    check_time(VERIFY_END)
    if not p or any(type(x) is not int or x <= 0 for x in p):
        raise ValueError("candidate is outside the conjecture's domain")

    def mex(values):
        x = 0
        while x in values:
            check_time(VERIFY_END)
            x += 1
        return x

    def option_values(b):
        check_time(VERIFY_END)
        values = set()
        for i, h in enumerate(b):
            for d in range(1, h + 1):
                check_time(VERIFY_END)
                if any(x % d for j, x in enumerate(b) if j != i):
                    continue
                child = list(b)
                child[i] -= d
                if child[i] == 0:
                    del child[i]
                child.sort()
                values.add(reference_g(tuple(child)))
        return values

    @lru_cache(maxsize=STATE_COUNT)
    def reference_g(b):
        # For the empty board this computes mex(empty set) = 0.
        return mex(option_values(b))

    try:
        values = option_values(p)
        actual_g = mex(values)
    finally:
        reference_g.cache_clear()

    actual_mask = 0
    for v in values:
        check_time(VERIFY_END)
        actual_mask |= 1 << v
    # A mex above the bound entails that every value from 0 through the bound occurs.
    if actual_g <= 2 * min(p) or actual_g != claimed_g or actual_mask != claimed_mask:
        raise RuntimeError("independent computation did not confirm the witness")
    return {"P": list(p), "g": actual_g, "distinct_successor_values": sorted(values)}


def run():
    covered = tested = 0

    def result(status, note, witness=None):
        checked = (
            f"First {covered} of {STATE_COUNT - 1} nonempty multisets of 1..{A} "
            f"heaps with sizes 1..{H}, ordered by (total stones, heap count, "
            f"nondecreasing heap tuple); SG computed throughout this prefix, "
            f"with direct bound comparisons on its {tested} boards satisfying "
            "min(P)/2^k < k+1, where k=v2(gcd(P))."
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for p, g, mask in scan():
            check_time(SEARCH_END)
            common = board_gcd(p)
            power = common & -common  # 2^k, so bit_length is k+1.
            covered += 1
            if p[0] // power >= power.bit_length():
                continue  # Covered by the corollary; its SG value is still stored.
            tested += 1
            if g > 2 * p[0]:
                try:
                    witness = verify(p, g, mask)
                except TimeoutError:
                    return result("error", "Independent verification reached its time limit.")
                return result("counterexample", "Independent computation confirmed the violation.", witness)
        if covered != STATE_COUNT - 1:
            raise RuntimeError("enumeration ended before covering the box")
    except TimeoutError:
        return result("none_found", "The search reached its time cutoff without finding a violation.")
    except (ArithmeticError, IndexError, MemoryError, RuntimeError, ValueError) as exc:
        return result("error", f"The computation stopped with {type(exc).__name__}: {exc}.")

    return result("none_found", "No counterexample was found in the complete finite box.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
