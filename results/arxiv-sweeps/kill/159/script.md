```python
import time

START = time.monotonic()
SEARCH_END = START + 735
VERIFY_END = START + 875

import json
from math import isqrt


# Search by increasing excess e = (n - 3*d)/2, hence by increasing
# maximum possible prime 3 + 2*e. At each excess, cheaper degrees go first.
MAX_EXCESS = 65_536


class Deadline(Exception):
    pass


class InvalidCertificate(Exception):
    pass


def poll(end):
    if time.monotonic() >= end:
        raise Deadline


def sieve(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(limit) + 1):
        poll(SEARCH_END)
        if prime[p]:
            start = p * p
            prime[start::p] = bytes((limit - start) // p + 1)
    return prime


def disconnected_cut(labels, pair_mask):
    # Nodes are feasible prime offsets. Two different offsets a,b coexist
    # precisely when bit a+b of pair_mask is set. Generate neighbors on
    # demand; neither fiber vertices nor an adjacency matrix are stored.
    pending = labels & -labels
    unseen = labels ^ pending
    while pending and unseen:
        poll(SEARCH_END)
        bit = pending & -pending
        pending ^= bit
        a = bit.bit_length() - 1
        new = unseen & (pair_mask >> a)
        unseen ^= new
        pending |= new
    return unseen


def verify(n, d, cut):
    # Independent of the sieve, representability masks, and graph traversal.
    # Strict reading: all positive odd primes, repetitions allowed, and a
    # move replaces two occurrences, not necessarily two different values.
    poll(VERIFY_END)
    if d < 3 or n < 3 * d or (n - d) % 2:
        raise InvalidCertificate("candidate outside the searched domain")

    upper = n - 3 * (d - 1)
    primes = []
    prime = bytearray(upper + 1)
    color = bytearray(upper + 1)
    cut_primes = []
    for p in range(3, upper + 1, 2):
        poll(VERIFY_END)
        for t in range(3, isqrt(p) + 1, 2):
            poll(VERIFY_END)
            if p % t == 0:
                break
        else:
            primes.append(p)
            prime[p] = 1
            if (cut >> ((p - 3) // 2)) & 1:
                cut_primes.append(p)
                color[p] = 1

    # Stream every sorted multiset from the definition. Verify that every
    # vertex is monochromatic and that both colors occur. This rules out
    # every crossing move directly: at least one occurrence stays unchanged.
    examples = [None, None]
    prefix = []

    def visit(first, slots, remaining):
        poll(VERIFY_END)
        if slots == 1:
            if not (first < len(primes) and primes[first] <= remaining <= upper):
                return
            if not prime[remaining]:
                return
            c = color[remaining]
            for p in prefix:
                poll(VERIFY_END)
                if color[p] != c:
                    raise InvalidCertificate("a multiset crosses the proposed prime cut")
            if examples[c] is None:
                examples[c] = prefix + [remaining]
            return

        for j in range(first, len(primes)):
            poll(VERIFY_END)
            p = primes[j]
            if slots * p > remaining:
                break
            prefix.append(p)
            visit(j, slots - 1, remaining - p)
            prefix.pop()

    visit(0, d, n)
    if examples[0] is None or examples[1] is None:
        raise InvalidCertificate("one side of the proposed cut has no vertex")
    return {
        "n": n,
        "d": d,
        "outside_multiset": examples[0],
        "inside_multiset": examples[1],
        "cut_primes": cut_primes,
    }


def search():
    complete_e = -1
    partial_d = 2
    verifying = False

    def result(status, note, witness=None):
        checked = [
            "For nonnegative n,d: d<=2 settled directly "
            "(at most one vertex for d<=1, complete graph for d=2)",
            "n<3d or n not congruent to d modulo 2 gives an empty fiber",
        ]
        if complete_e >= 0:
            checked.append(
                f"for n=3d+2e, all d>=3 and all integers 0<=e<={complete_e} "
                "settled by exact computation and induction"
            )
        if partial_d >= 3:
            checked.append(f"also e={complete_e + 1}, 3<=d<={partial_d}")
        if witness is not None:
            checked.append(f"verified disconnected at n={witness['n']}, d={witness['d']}")
        return {
            "status": status,
            "checked": "; ".join(checked),
            "witness": witness,
            "note": note,
        }

    try:
        prime = sieve(3 + 2 * MAX_EXCESS)
        offsets = 0

        # Offset a denotes prime 3+2a. Offset zero pads a representation
        # to exactly d entries, so "at most d" positive offsets is exact.
        # At excess e, bit b of R[k] says e-b needs at most k positive
        # offsets. Store thresholds only through the first all-ones mask.
        R = [1]  # e=0, k=0
        for e in range(MAX_EXCESS + 1):
            poll(SEARCH_END)
            if prime[3 + 2 * e]:
                offsets |= 1 << e

            if e:
                fits = False  # positive e cannot fit in zero slots
                for k in range(len(R)):
                    poll(SEARCH_END)
                    shifted = R[k] << 1
                    R[k] = shifted | int(fits)
                    # Bit a>0 of shifted describes e-a at threshold k.
                    # Choosing one such prime makes e fit in k+1 slots.
                    fits = bool(shifted & offsets)
                if not (R[-1] & 1):
                    # Only e was missing; offset 1 (prime 5) extends e-1.
                    if not fits:
                        raise ArithmeticError("offset one failed to extend the previous range")
                    R.append((1 << (e + 1)) - 1)

            # Induct on (e,d) lexicographically. Vertices containing a fixed
            # prime of offset a form a connected class: delete one copy,
            # use connectivity at (e-a,d-1), then lift the path. For d>=3
            # every move retains a prime, so connectivity is EXACTLY that of
            # the class-intersection graph, with empty classes omitted.
            M = len(R) - 1
            for d in range(3, M + 2):
                poll(SEARCH_END)
                labels = offsets & R[d - 1]
                cut = disconnected_cut(labels, R[d - 2])
                if cut:
                    verifying = True
                    witness = verify(3 * d + 2 * e, d, cut)
                    return result(
                        "counterexample",
                        "The two multisets lie on opposite sides of a verified cut that no binary move can cross.",
                        witness,
                    )
                partial_d = d

            # For every d>=max(3,M+2), every positive feasible offset a
            # coexists with zero: e-a fits in d-2 slots. Zero itself is
            # feasible since e fits in d-1 slots. Thus the intersection
            # graph is connected, and induction on d settles the whole tail.
            complete_e = e
            partial_d = 2

        return result("none_found", "Every nonempty fiber in the stated range was connected.")

    except Deadline:
        if verifying:
            return result("error", "Independent verification timed out, so no witness is reported.")
        return result("none_found", "The search deadline was reached without finding a disconnection.")
    except (InvalidCertificate, ArithmeticError, MemoryError, RecursionError) as exc:
        return result("error", f"Computation failed: {str(exc) or type(exc).__name__}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
