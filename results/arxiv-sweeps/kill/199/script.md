```python
import time

DEADLINE = time.monotonic() + 855

import json
from itertools import combinations
from math import gcd, isqrt

MAX_Q = 97

# Strict reading: the question asks which orders admit a decomposition; it
# does not assert that all do. Report exact yes/no decisions in "checked".
# A no decision refutes blanket existence, not the stated question.


class DeadlineReached(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


def is_prime(n):
    for d in range(2, isqrt(n) + 1):
        poll()
        if n % d == 0:
            return False
    return n >= 2


def quotient_word(block, n):
    """Order these differences into a Hamilton cycle modulo k that lifts to n."""
    k = len(block)
    total = sum(block)
    if total % k or gcd(total // k, n // k) != 1:
        return None

    # Rotate the word to put block[0] first. Differences equal modulo k
    # are interchangeable for the quotient walk; the lift uses their exact values.
    path = [block[0]]
    first = block[0] % k
    buckets = [[] for _ in range(k)]
    for d in block[1:]:
        poll()
        buckets[d % k].append(d)
    choices = sorted((r for r in range(1, k) if buckets[r]),
                     key=lambda r: -len(buckets[r]))

    def walk(x, seen):
        poll()
        last = len(path) == k - 1
        for r in choices:
            poll()
            bucket = buckets[r]
            if not bucket:
                continue
            y = (x + r) % k
            if last:
                if y == 0:
                    return tuple(path) + (bucket[-1],)
                continue
            bit = 1 << y
            if seen & bit:
                continue
            d = bucket.pop()
            path.append(d)
            result = walk(y, seen | bit)
            if result is not None:
                return result
            path.pop()
            bucket.append(d)
        return None

    return walk(first, 1 | (1 << first))


def solve(p, q):
    """Return one decomposition in orbit-word form, or exhaustively decide no."""
    n = p * q

    # Translation permutes the (n-1)/2 cycles, so an orbit size k divides n
    # and is less than n: k=1,p,q. Translation by k fixes a representative,
    # whose outgoing difference therefore depends only on the tail modulo k.
    # Its projection must be a single k-cycle since it visits every residue.
    # One residue using difference d accounts, across the k translates, for
    # every arc of difference d exactly once. Thus all orbit blocks partition
    # the differences and a k-block has k distinct entries.
    #
    # Conversely a quotient cycle with step sum S lifts to a Hamilton cycle
    # precisely when gcd(S/k,n/k)=1: each lap advances by S within a fibre.
    # Its k translates cover exactly the arcs of that block. Consequently
    # different blocks can be ordered independently.

    def pack(left):
        poll()
        mp = tuple(d for d in left if d % p == 0)
        mq = tuple(d for d in left if d % q == 0)
        if not mp and not mq:
            # Any unit-only block can be replaced by singleton unit cycles.
            return tuple((d,) for d in left)

        # A multiple of q cannot be a singleton or a quotient step modulo q
        # (it would be a loop), so it needs a p-block, and conversely for p.
        k, forced, other = (p, mq, mp) if mq else (q, mp, mq)
        h = n // k
        units = tuple(d for d in left if d % p and d % q)
        reserve = h * ((len(other) + h - 1) // h)

        # Enumerate the block containing forced[0], not permutations of blocks.
        for count in range(min(k, len(forced)), 0, -1):
            poll()
            still = len(forced) - count
            if len(left) - k < reserve + k * ((still + k - 1) // k):
                continue
            if k - count > len(units):
                continue
            for more in combinations(forced[1:], count - 1):
                poll()
                required = (forced[0],) + more
                for extra in combinations(units, k - count):
                    poll()
                    block = required + extra
                    word = quotient_word(block, n)
                    if word is None:
                        continue
                    used = set(block)
                    rest = pack(tuple(d for d in left if d not in used))
                    if rest is not None:
                        return (word,) + rest
        return None

    return pack(tuple(range(1, (n - 1) // 2 + 1)))


def verify(n, words):
    """Check actual walks, actual arc ownership, and one global color permutation."""
    m = (n - 1) // 2
    owner = [[-1] * (m + 1) for _ in range(n)]
    color = 0
    for word in words:
        poll()
        for start in range(len(word)):
            poll()
            x = start
            seen = 0
            for i in range(n):
                poll()
                y = (x + word[i % len(word)]) % n
                d = (y - x) % n
                if seen & (1 << x) or not 1 <= d <= m:
                    raise ValueError("invalid Hamilton walk")
                if owner[x][d] != -1:
                    raise ValueError("arc covered twice")
                seen |= 1 << x
                owner[x][d] = color
                x = y
            if x != start:
                raise ValueError("walk does not close")
            color += 1
    if color != m:
        raise ValueError("incorrect number of cycles")

    image = [-1] * m
    for x in range(n):
        poll()
        for d in range(1, m + 1):
            poll()
            a = owner[x][d]
            b = owner[(x + 1) % n][d]
            if a < 0 or b < 0:
                raise ValueError("uncovered tournament arc")
            if image[a] not in (-1, b):
                raise ValueError("translation splits a color class")
            image[a] = b
    if sorted(image) != list(range(m)):
        raise ValueError("translation does not permute the colors")


def main():
    done = []
    active = None
    suffix = ""
    status = "none_found"
    note = "Neither a yes nor a no decision refutes the stated classification question."
    try:
        # Smallest maximum quotient length first, then smallest tournament.
        # This starts with (3,5), (3,7), (5,7); no prior checks were reported.
        for q in range(5, MAX_Q + 1, 2):
            poll()
            if not is_prime(q):
                continue
            for p in (3, 5):
                poll()
                if q <= p:
                    continue
                active = f"({p},{q})"
                words = solve(p, q)
                if words is not None:
                    verify(p * q, words)
                done.append(active + ("=no" if words is None else "=yes"))
                active = None
    except DeadlineReached:
        suffix = "; wall-time cutoff"
    except (ValueError, ArithmeticError, LookupError, RuntimeError, MemoryError) as exc:
        status = "error"
        note = f"Search failed with {type(exc).__name__}: {exc}."

    if active is not None:
        suffix += f"; incomplete and not counted: {active}"
    checked = (
        f"Completed (p,q) decisions, increasing prime q <= {MAX_Q} then p in "
        "{3,5} with p<q; yes means admits a cyclic Hamilton decomposition: "
        + (", ".join(done) or "none") + suffix
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": None, "note": note}))


if __name__ == "__main__":
    main()
```
