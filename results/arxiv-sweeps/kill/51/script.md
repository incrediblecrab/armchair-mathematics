```python
import json
import time

START = time.monotonic()
SEARCH_BY = START + 850
VERIFY_BY = START + 890  # Leave time to format and print the result.
REPORTED = {245, 297, 333, 288, 320, 340}

# Encode trits 0, 1, 2 as 00, 01, 11: the low bit means "nonzero".
INCREMENT = {0: 1, 1: 3, 3: 0}


class Case:
    def __init__(self, k):
        self.k = k
        g = (k - 1) // 4
        w = 4 * g + 1
        self.full = (1 << (2 * k)) - 1
        self.oldest_low_bit = 1 << (2 * (k - 1))

        # Start at r=k+1. The recurrence first adds k-1 zeros, then 1,
        # so x[k+1] through x[2k] are k-1 ones followed by a two.
        # The oldest trit is on the left.
        self.state = (self.full // 3) | 2

        # Strict reading: exactly the specified zeros INSIDE the window;
        # neither neighboring term outside it is constrained.
        low_bits = ((1 << (2 * w)) - 1) // 3
        every_fourth = ((1 << (8 * (g + 1))) - 1) // 255
        shift = 2 * (k - w)
        self.mask = low_bits << shift
        self.required = (low_bits ^ every_fourth) << shift

        self.count = 0
        self.hit = False
        self.anchor = self.state
        self.anchor_index = 0

    def advance(self, limit):
        i, s = self.count, self.state
        anchor, a = self.anchor, self.anchor_index
        checkpoint = 2 * a + 1
        mask, required = self.mask, self.required
        full, top = self.full, self.oldest_low_bit
        repeat = None

        while i < limit:
            if (i & 255) == 0 and time.monotonic() >= SEARCH_BY:
                break

            # Brent checkpoints at offsets 0, 1, 3, 7, ... . Compare
            # complete ordered k-blocks, not just their zero patterns.
            if i != a and s == anchor:
                repeat = (self.k + 1 + a, self.k + 1 + i)
                break
            if i == checkpoint:
                anchor, a = s, i
                checkpoint = 2 * i + 1

            i += 1
            if (s & mask) == required:
                self.hit = True
                break

            digit = s & 3
            if s & top:  # Both nonzero trits square to 1 modulo 3.
                digit = INCREMENT[digit]
            s = ((s << 2) & full) | digit

        self.count, self.state = i, s
        self.anchor, self.anchor_index = anchor, a
        return repeat


def verify(k, a, b):
    """Independent scalar replay; a and b are 1-based block starts."""
    g = (k - 1) // 4
    if not (k >= 2 and k % 4 in (0, 1) and g >= 1 and k + 1 <= a < b):
        raise ValueError("out-of-domain repeat certificate")

    ring = [0] * (k - 1) + [1]
    head, last = 0, 1
    saved = None

    for n in range(k + 1, b + k):
        if (n & 255) == 0 and time.monotonic() >= VERIFY_BY:
            raise TimeoutError("independent scalar replay did not finish")

        last = (last + ring[head] ** 2) % 3
        ring[head] = last
        head = (head + 1) % k
        r = n - k + 1  # ring[head] is now x_r.
        if r < k + 1:
            continue
        if r == a:
            saved = ring[head:] + ring[:head]
        if r == b:
            if saved != ring[head:] + ring[:head]:
                raise ArithmeticError("the claimed ordered blocks differ on replay")
            return saved

        # Test each start through b-1 directly. Since 4g+1 <= k, the
        # ring already includes the whole window, even if it crosses b.
        if ring[head] == 0:
            for j in range(1, 4 * g + 1):
                if (j & 127) == 0 and time.monotonic() >= VERIFY_BY:
                    raise TimeoutError("independent window verification did not finish")
                if (ring[(head + j) % k] == 0) != (j % 4 == 0):
                    break
            else:
                raise ArithmeticError(f"replay found an attaining window at k={k}, r={r}")

    raise ArithmeticError("replay did not reach the second block")


def search(cases):
    expired = (
        "none_found", None,
        "Time expired with unresolved prefixes, which do not exclude later matches.",
    )
    # Dovetail in increasing k so one long orbit cannot block the rest.
    # Doubling the bit-work budget gives cheaper, smaller blocks more starts.
    budget = 1 << 16
    while time.monotonic() < SEARCH_BY:
        for case in cases:
            if time.monotonic() >= SEARCH_BY:
                return expired
            if case.hit:
                continue
            repeat = case.advance(budget // case.k)
            if repeat is not None:
                a, b = repeat
                block = verify(case.k, a, b)
                # Equal k-blocks imply equal futures. Every start >= b
                # therefore reduces to a tested start in [a,b).
                witness = {
                    "k": case.k,
                    "g": (case.k - 1) // 4,
                    "equal_block_starts": [a, b],
                    "repeated_block": block,
                }
                return (
                    "counterexample", witness,
                    "Direct replay excluded every eligible window before the repeated block, and periodicity covers all later starts.",
                )
        if all(case.hit for case in cases):
            return "none_found", None, "Every scheduled k attained the bound."
        budget *= 2
    return expired


def main():
    # k=4 has g=0 and is not subject to the positive-gap existence claim.
    # Include the suggested 5..80 range and new k beyond 340; skip only
    # the six reported examples among eligible k in this band.
    cases = [
        Case(k) for k in range(5, 401)
        if k % 4 in (0, 1) and k not in REPORTED
    ]
    try:
        status, witness, note = search(cases)
    except (TimeoutError, ArithmeticError, ValueError, LookupError, MemoryError) as exc:
        status, witness = "error", None
        note = f"The search could not certify a result ({type(exc).__name__}: {exc})."

    hits, misses = [], []
    for case in cases:
        if case.count:
            group = hits if case.hit else misses
            group.append(f"{case.k}:{case.k + case.count}")
    checked = (
        "Each k:e denotes all starts k+1 <= r <= e inclusive; "
        f"first match at e [{', '.join(hits)}]; "
        f"no match through e [{', '.join(misses)}]; unlisted k not tested."
    )
    if witness is not None:
        checked += f" Replay and periodicity certify all r >= k+1 for k={witness['k']}."
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
