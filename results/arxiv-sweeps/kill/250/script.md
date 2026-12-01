```python
import time

START = time.monotonic()
deadline = START + 850  # Reserve time for independent verification and output.

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


# Strict reading: opposite arcs are allowed, loops are not, and the comparison
# is for ALL real n-1 <= x <= y, including the endpoint and with no upper bound.
# Duplicate copies of an arc, if permitted, do not change any valid colouring.


def row_tuples(degrees, neighbours):
    """Stream graphs with these outdegrees, in lexicographic target-list order."""
    rows = [0] * len(degrees)

    def visit(i):
        if i == len(rows):
            yield tuple(rows)
            return
        for targets in combinations(neighbours[i], degrees[i]):
            tick()
            rows[i] = sum(1 << j for j in targets)
            yield from visit(i + 1)

    yield from visit(0)


def partition_counts(rows):
    n = len(rows)
    counts = [0] * (n + 1)
    blocks = [0] * n
    dag_cache = {}

    def acyclic(mask):
        if mask in dag_cache:
            return dag_cache[mask]
        s = mask
        while s:
            tick()
            remaining = s
            while remaining:
                bit = remaining & -remaining
                if not (rows[bit.bit_length() - 1] & s):
                    break
                remaining ^= bit
            if not remaining:  # Nonempty induced subgraph with no sink.
                break
            s ^= bit
        ok = not s
        if len(dag_cache) < 64:
            dag_cache[mask] = ok
        return ok

    def visit(v, k):
        tick()
        if v == n:
            counts[k] += 1
            return
        bit = 1 << v
        for i in range(k):
            old = blocks[i]
            if acyclic(old | bit):
                blocks[i] = old | bit
                visit(v + 1, k)
                blocks[i] = old
        # Order blocks by their first vertex, counting each partition once.
        blocks[k] = bit
        visit(v + 1, k + 1)

    visit(0, 0)
    return tuple(counts)


def value(p, z):
    result = 0
    for c in reversed(p):  # Coefficients in ascending degree.
        result = result * z + c
    return result


def negative_argument(h):
    """Return a positive rational t with h(t)<0, or certify none exists."""
    if all(c >= 0 for c in h):
        return None
    f = list(h)
    while not f[-1]:
        f.pop()
    while not f[0]:
        f.pop(0)  # Removing powers of t preserves sign for t>0.

    # Strictly beyond the Cauchy bound for every root.
    right = Fraction(2 + max(map(abs, f)) // abs(f[-1]))
    if value(f, right) < 0:
        return right
    if f[0] < 0:
        t = Fraction(1)
        while value(f, t) >= 0:
            tick()
            t /= 2
        return t

    # Both endpoints are positive. Split only intervals that could enclose
    # a negative region: such an interval needs at least two distinct roots.
    chain = [f, [i * f[i] for i in range(1, len(f))]]
    while True:
        tick()
        rem = list(map(Fraction, chain[-2]))
        divisor = chain[-1]
        while len(rem) >= len(divisor):
            tick()
            offset = len(rem) - len(divisor)
            factor = rem[-1] / divisor[-1]
            for j, c in enumerate(divisor):
                rem[offset + j] -= factor * c
            while rem and not rem[-1]:
                rem.pop()
        if not rem:
            break
        chain.append([-c for c in rem])

    def variations(z):
        last = changes = 0
        for p in chain:
            v = value(p, z)
            if v:
                sign = 1 if v > 0 else -1
                changes += last == -sign
                last = sign
        return changes

    left = Fraction(0)
    stack = [(left, variations(left), right, variations(right))]
    while stack:
        tick()
        lo, vlo, hi, vhi = stack.pop()
        if vlo - vhi < 2:
            continue
        mid = (lo + hi) / 2
        v = value(f, mid)
        while v == 0:  # Keep Sturm endpoints off roots, including repeated ones.
            tick()
            mid = (lo + mid) / 2
            v = value(f, mid)
        if v < 0:
            return mid
        vmid = variations(mid)
        stack.append((mid, vmid, hi, vhi))
        stack.append((lo, vlo, mid, vmid))
    return None


@lru_cache(maxsize=2048)
def find_decrease(counts):
    n = len(counts) - 1
    a = n - 1
    # Expand P(a+t) in t using the falling factorial for each block count.
    p = [0] * (n + 1)
    basis = [1]
    for k, count in enumerate(counts):
        for i, c in enumerate(basis):
            p[i] += count * c
        if k < n:
            basis = [u + (a - k) * v
                     for u, v in zip([0] + basis, basis + [0])]
    h = [(i - n) * p[i] + a * (i + 1) * p[i + 1] for i in range(n)]
    # By continuity and the mean value theorem, failure on the closed ray
    # is equivalent to H(a+t)<0 somewhere with t>0.
    return negative_argument(h)


def make_witness(rows, counts, t):
    n = len(rows)
    x = Fraction(n - 1) + t

    def polynomial(z):
        total, falling = 0, 1
        for k, c in enumerate(counts):
            total += c * falling
            falling *= z - k
        return total

    px = polynomial(x)
    step = Fraction(1)
    while True:
        tick()
        y = x + step
        if px * y**n > polynomial(y) * x**n:
            break
        step /= 2
    return {
        "n": n,
        "arcs": [[i, j] for i in range(n) for j in range(n)
                 if rows[i] & (1 << j)],
        "x": str(x),
        "y": str(y),
    }


def verify(witness):
    # Rebuild solely from the output fields. Count maps at n+1 positive
    # integers, using transitive closure rather than the partition/DAG code.
    n = witness["n"]
    arcs = [tuple(e) for e in witness["arcs"]]
    x, y = Fraction(witness["x"]), Fraction(witness["y"])
    if n < 2 or not (n - 1 <= x < y) or len(set(arcs)) != len(arcs):
        return False
    if any(not (0 <= i < n and 0 <= j < n and i != j) for i, j in arcs):
        return False

    samples = []
    for q in range(1, n + 2):
        total = 0
        for colours in product(range(q), repeat=n):  # Iterator, not a table.
            tick()
            reach = [0] * n
            for i, j in arcs:
                if colours[i] == colours[j]:
                    reach[i] |= 1 << j
            for k in range(n):
                for i in range(n):
                    if reach[i] & (1 << k):
                        reach[i] |= reach[k]
            if all(not (reach[i] & (1 << i)) for i in range(n)):
                total += 1
        samples.append(total)

    def interpolate(z):
        total = 0
        for i, count in enumerate(samples, 1):
            tick()
            term = Fraction(count)
            for j in range(1, n + 2):
                if i != j:
                    term *= (z - j) / (i - j)
            total += term
        return total

    return interpolate(x) * y**n > interpolate(y) * x**n


def main():
    global deadline
    complete = 1
    active = None
    done = 0
    verifying = False

    def report(status, note, witness=None):
        ranges = []
        if complete >= 2:
            ranges.append(f"all loopless digraphs for 2 <= n <= {complete}")
        if active is not None:
            n, ds = active
            ranges.append(
                f"n={n}, up to relabelling: all nondecreasing outdegree tuples "
                f"before {ds} in (sum, tuple) order, plus the first {done} graphs "
                f"of tuple {ds} in lexicographic order of their rows "
                f"(row i is the increasing list of targets from vertex i, "
                f"vertices 0 through {n-1})"
            )
        checked = "; ".join(ranges) if ranges else "no graphs"
        return {"status": status, "checked": checked + "; full real interval",
                "witness": witness, "note": note}

    try:
        for n in range(2, 7):
            neighbours = [tuple(j for j in range(n) if j != i) for i in range(n)]
            full = (1 << n) - 1
            for m in range(n * (n - 1) + 1):
                for ds in combinations_with_replacement(range(n), n):
                    tick()
                    if sum(ds) != m:
                        continue
                    active, done = (n, ds), 0
                    # A sink or source belongs to no directed cycle, so deleting
                    # it leaves the normalized polynomial unchanged. The smaller
                    # order is already certified (at order one the ratio is 1).
                    if ds[0] == 0:
                        done = prod(comb(n - 1, d) for d in ds)
                        continue
                    for rows in row_tuples(ds, neighbours):
                        tick()
                        targets = 0
                        for mask in rows:
                            targets |= mask
                        if targets == full:
                            counts = partition_counts(rows)
                            t = find_decrease(counts)
                            if t is not None:
                                verifying = True
                                deadline = START + 890
                                w = make_witness(rows, counts, t)
                                if not verify(w):
                                    raise ArithmeticError("independent verification failed")
                                done += 1
                                return report("counterexample",
                                              "Direct map counts confirm a strict decrease.", w)
                        done += 1
            complete, active = n, None
        return report("none_found", "The finite search range was exhausted.")
    except TimeUp:
        if verifying:
            return report("error", "A candidate could not be verified within the time budget.")
        return report("none_found", "The search time budget expired.")
    except (ArithmeticError, ValueError, RuntimeError, MemoryError) as exc:
        return report("error", f"The computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
