```python
import time
from array import array
from bisect import bisect_left
from heapq import heappop, heapreplace
import json
from math import isqrt

DEADLINE = time.monotonic() + 870  # Leave time for cleanup and reporting.
LO = 10**10 + 1
COUNT = 1000
HI = LO + COUNT - 1


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def two_term_values():
    """Sorted distinct b = y²(1+t²) <= HI, including zero."""
    heap = []
    for y in range(1, isqrt(HI) + 1):
        tick()
        yy = y * y
        heap.append((yy, yy, 0))  # Increasing initial values already form a heap.

    values = array("Q", [0])
    while heap:
        tick()
        b, yy, t = heap[0]
        if b != values[-1]:
            values.append(b)
        t += 1
        successor = yy * (1 + t * t)
        if successor <= HI:
            heapreplace(heap, (successor, yy, t))
        else:
            heappop(heap)
    return values


def left_terms(values):
    yield 0  # x = 0
    for s in values:
        tick()
        # s = z²(1+u²): try the degenerate z=0 branch first, then increasing s.
        k = 1 + s
        for x in range(1, isqrt(HI // k) + 1):
            tick()
            yield k * x * x


def screen(done):
    # Strict domain: n > 0, all five variables integral, zeros allowed.
    # Absolute values suffice because all products are squared. The reported
    # residue classes are not a hypothesis: test the entire interval.
    values = two_term_values()
    remaining = len(done)
    for a in left_terms(values):
        tick()
        # Transpose the square-divisor search: each generated a certifies
        # r = x²(1+s), so match every b for which a+b lies in the target block.
        j = bisect_left(values, LO - a)
        while j < len(values):
            tick()
            i = a + values[j] - LO
            if i >= len(done):
                break
            if not done[i]:
                done[i] = 1
                remaining -= 1
                if remaining == 0:
                    return
            j += 1


def independently_absent(n):
    # Rebuild from the unfactored definition, using no primary-search table.
    # For y>0, |yt| runs through exactly the nonnegative multiples of y.
    residuals = {n}  # y = 0
    for y in range(1, isqrt(n) + 1):
        tick()
        rest = n - y * y
        for yt in range(0, isqrt(rest) + 1, y):
            tick()
            residuals.add(rest - yt * yt)

    if 0 in residuals:  # x = 0
        return False
    for x in range(1, isqrt(n) + 1):
        tick()
        xx = x * x
        if xx in residuals:  # z = 0 forces xzu = 0
            return False
        for xz in range(x, isqrt(n - xx) + 1, x):
            tick()
            subtotal = xx + xz * xz
            for xzu in range(0, isqrt(n - subtotal) + 1, xz):
                tick()
                if subtotal + xzu * xzu in residuals:
                    return False
    return True


def search(done):
    root = isqrt(HI)
    # Each y contributes at most 1 + root//y entries. Each dyadic band
    # of y contributes at most root to the sum of root//y. This caps both
    # the primary array and the independent residual set before allocation.
    if 1 + root * (1 + root.bit_length()) > 2_000_000:
        return "error", None, "The interval exceeds the working-memory cap."

    screen(done)
    for i, represented in enumerate(done):
        tick()
        if not represented:
            n = LO + i
            absent = independently_absent(n)
            done[i] = 1
            if absent:
                return (
                    "counterexample", {"n": n},
                    "Independent enumeration of the defining squares confirmed no representation.",
                )
            return "error", None, f"The primary search missed a representation of {n}."
    return "none_found", None, "Every integer in the checked interval has a representation."


def coverage(done):
    # Fixed 1001-step reporting loop, including after a timeout.
    spans = []
    start = None
    for n, decided in enumerate(done + b"\x00", LO):
        if decided and start is None:
            start = n
        elif not decided and start is not None:
            end = n - 1
            spans.append(str(start) if start == end else f"{start}..{end}")
            start = None
    return "Fully decided n (inclusive): " + (", ".join(spans) or "none")


if __name__ == "__main__":
    done = bytearray(COUNT)
    try:
        status, witness, note = search(done)
    except TimeLimit:
        status, witness = "none_found", None
        note = "The time budget expired; unresolved integers are omitted from checked."
    except MemoryError:
        status, witness = "error", None
        note = "The search could not allocate its bounded working memory."

    print(json.dumps({
        "status": status, "checked": coverage(done), "witness": witness, "note": note
    }))
```
