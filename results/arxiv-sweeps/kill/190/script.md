```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 855
VERIFY_END = START + 888

import json
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, isqrt


class Deadline(Exception):
    pass


def check_time(end=SEARCH_END):
    if monotonic() >= end:
        raise Deadline


class Grid:
    """Point IDs are big-endian base-(d+1) numerators, with denominator d."""

    def __init__(self, k, d):
        self.k, self.d, self.q = k, d, d + 1
        self.size = self.q ** k
        self.root = (0, (0,) * k)
        self.identity = (2 * k - 1, tuple(range(k)))

        if k == 4:
            # Multiply the entire inequality by d^4.
            self.weights = tuple(s * s for s in range(k * d * d + 1))
            self.cutoff = 2 * k * k * d ** 4
        elif (k, d) == (5, 1):
            # For squared distance h the weight is sqrt(h^5). All weights
            # are algebraic integers in Q(sqrt(2),sqrt(3),sqrt(5)), degree 8.
            # A difference of two sums of <=9 edges has all conjugates of
            # magnitude < 18*56 < 2^11. If nonzero, its norm is a nonzero
            # integer, so its magnitude exceeds 2^-77. This applies also
            # to partial paths and to the bound (two edges of type h=5).
            #
            # Scaling by 2^112 and flooring each edge changes a difference
            # by <18 units. Thus unequal true costs retain their order in
            # the DP, and a final difference >18 is equivalent to strict
            # excess. Equal true costs can never produce a false excess.
            self.weights = tuple(isqrt((h ** 5) << 224) for h in range(6))
            self.cutoff = 2 * self.weights[5] + 18
        else:
            raise ValueError("unsupported search grid")

    @lru_cache(maxsize=128)
    def coords(self, x):
        a = [0] * self.k
        for j in range(self.k - 1, -1, -1):
            x, a[j] = divmod(x, self.q)
        return tuple(a)

    @lru_cache(maxsize=1024)
    def edge(self, x, y):
        if self.d == 1:
            s = bin(x ^ y).count("1")
        else:
            s = sum((a - b) ** 2 for a, b in zip(self.coords(x), self.coords(y)))
        return self.weights[s]

    @lru_cache(maxsize=128)
    def rigid_axes(self, ranks):
        top = 2 * self.k - 1
        order = sorted(range(self.k), key=lambda j: min(ranks[j], top - ranks[j]))
        return tuple(j if ranks[j] < self.k else ~j for j in order)

    @lru_cache(maxsize=4096)
    def advance(self, frame, x):
        """Least image of the next row while keeping earlier row images least."""
        if frame == self.identity:
            return x, frame
        top, ranks = frame
        digits = self.coords(x)
        image = 0
        if top == 2 * self.k - 1:
            # All signed column histories differ: only one map remains.
            for j in self.rigid_axes(ranks):
                v = digits[j] if j >= 0 else self.d - digits[~j]
                image = image * self.q + v
            return image, frame

        # A column history is its entries on the already selected rows.
        # Rank the histories of all axes AND their reflections together;
        # reflection reverses this ranking. To minimize the row sequence
        # lexicographically, take each column's lesser orientation and
        # sort the resulting columns. Ties remain free for the next row.
        ext = tuple(r * self.q + v for r, v in zip(ranks, digits))
        high = top * self.q + self.d
        least = sorted(min(e, high - e) for e in ext)
        for e in least:
            image = image * self.q + e % self.q
        levels = sorted(set(ext).union(high - e for e in ext))
        rank = {v: i for i, v in enumerate(levels)}
        return image, (len(levels) - 1, tuple(rank[e] for e in ext))

    def canonical(self, points, remaining, frame):
        """Can no reordering and cube symmetry beat the sorted input tuple?"""
        check_time()
        if frame == self.identity:
            return True
        i = len(points) - len(remaining)
        if frame[0] == 2 * self.k - 1:
            images = tuple(sorted(self.advance(frame, x)[0] for x in remaining))
            return images >= points[i:]

        target = points[i]
        ties = []
        for j, x in enumerate(remaining):  # at most nine rows
            value, nxt = self.advance(frame, x)
            if value < target:
                return False
            if value == target:
                ties.append((j, nxt))
        if len(remaining) > 1:
            for j, nxt in ties:
                rest = remaining[:j] + remaining[j + 1:]
                if not self.canonical(points, rest, nxt):
                    return False
        return True

    def representatives(self, n, prefix, frame):
        check_time()
        if len(prefix) == n:
            yield prefix
            return
        start = prefix[-1] + 1 if prefix else 0
        stop = self.size - (n - len(prefix)) + 1
        for x in range(start, stop):
            check_time()
            image, nxt = self.advance(frame, x)
            if image != x:
                continue
            points = prefix + (x,)
            # Every initial segment of the lex-least sorted representative
            # is itself least: a smaller image of a prefix would also make
            # the full sorted image smaller. Hence this pruning is complete.
            if self.canonical(points, points, self.root):
                yield from self.representatives(n, points, nxt)

    def minimum(self, ids):
        n = len(ids)
        if self.k == 5 and n > 9:
            raise ValueError("tour size outside the certified weight encoding")
        w = [[0] * n for _ in ids]
        for i in range(n):
            check_time()
            for j in range(i):
                w[i][j] = w[j][i] = self.edge(ids[j], ids[i])

        @lru_cache(maxsize=512)
        def finish(i, mask):
            check_time()
            if not mask:
                return w[i][0]
            best = None
            left = mask
            while left:  # at most eight choices; every new DP state checks time
                bit = left & -left
                j = bit.bit_length()  # bit zero denotes point 1
                cost = w[i][j] + finish(j, mask ^ bit)
                if best is None or cost < best:
                    best = cost
                left ^= bit
            return best

        try:
            return finish(0, (1 << (n - 1)) - 1)
        finally:
            finish.cache_clear()
            del finish


def verify(k, d, points):
    # Independent verifier: use the actual witness coordinates, no point
    # IDs, symmetry tests, encoded edge weights, or subset recurrence.
    # Strict reading: a nonempty SET, all points visited once, closing edge
    # included, and EVERY cyclic ordering must strictly exceed the bound.
    check_time(VERIFY_END)
    if type(k) is not int or k < 4 or type(d) is not int or d < 1 or not points:
        return False
    seen = set()
    for p in points:
        check_time(VERIFY_END)
        if len(p) != k or any(type(a) is not int or not 0 <= a <= d for a in p):
            return False
        if tuple(p) in seen:
            return False
        seen.add(tuple(p))

    def radical(s):
        # Return b,c such that sqrt(s^k) = c*sqrt(b), with b squarefree.
        if k % 2 == 0 or s == 0:
            return 1, s ** (k // 2)
        b, c, j = s, s ** (k // 2), 2
        while j * j <= b:
            check_time(VERIFY_END)
            while b % (j * j) == 0:
                check_time(VERIFY_END)
                b //= j * j
                c *= j
            j += 1
        return b, c

    def positive(coeff):
        terms = [(b, c) for b, c in coeff.items() if c]
        if not terms:
            return False
        # Distinct squarefree radicals (including 1) are linearly
        # independent over Q, so refinement terminates for a nonzero sum.
        bits = 8
        while True:
            check_time(VERIFY_END)
            lo = hi = 0
            for b, c in terms:
                check_time(VERIFY_END)
                z = b << (2 * bits)
                a = isqrt(z)
                u = a + (a * a != z)
                lo += c * (a if c > 0 else u)
                hi += c * (u if c > 0 else a)
            if lo > 0:
                return True
            if hi <= 0:
                return False
            bits *= 2

    b0, c0 = radical(k)
    for order in permutations(range(1, len(points))):
        check_time(VERIFY_END)
        coeff = {b0: -2 * d ** k * c0}
        prev = 0
        for j in order + (0,):
            check_time(VERIFY_END)
            s = sum((x - y) ** 2 for x, y in zip(points[prev], points[j]))
            b, c = radical(s)
            coeff[b] = coeff.get(b, 0) + c
            prev = j
        if not positive(coeff):
            return False
    return True


def estimated_work(job):
    k, d, n = job
    group = (1 << k) * factorial(k)
    reps = (comb((d + 1) ** k, n) + group - 1) // group
    return reps * n * n * (1 << (n - 1)), n, k, d


def main():
    # The stated asymptotic is not an exact result for any search grid.
    # Include nine-point vertex sets beyond the suggested size-eight test.
    # Singletons cost zero; a two-point tour costs at most twice the cube
    # diameter to the kth power. Neither can refute the conjecture.
    jobs = [(k, d, n) for k, d, last in ((4, 1, 9), (5, 1, 9), (4, 2, 6))
            for n in range(3, last + 1)]
    grids = {}
    ranges = []
    active = last_ids = witness = None
    count = 0
    verifying = False
    status = "none_found"
    note = "No tested set had minimum tour cost strictly above the bound."

    try:
        for k, d, n in sorted(jobs, key=estimated_work):
            active = "k={},d={},n={}".format(k, d, n)
            count, last_ids = 0, None
            check_time()
            if (k, d) not in grids:
                grids[k, d] = Grid(k, d)
            g = grids[k, d]
            for ids in g.representatives(n, (), g.root):
                check_time()
                if g.minimum(ids) > g.cutoff:
                    verifying = True
                    points = tuple(g.coords(x) for x in ids)
                    if not verify(k, d, points):
                        raise ArithmeticError("independent tour verification disagreed")
                    witness = {"k": k, "denominator": d, "point_numerators": points}
                    status = "counterexample"
                    note = "Every cyclic ordering of the listed points strictly exceeds the bound."
                count += 1
                last_ids = ids
                if witness is not None:
                    break
            if witness is not None:
                break
            ranges.append("{}: all {} representatives".format(active, count))
            active = None
    except Deadline:
        if verifying:
            status = "error"
            note = "A candidate could not be independently verified before the deadline."
        else:
            note = "The search reached its time cutoff without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "The computation stopped on {}: {}.".format(type(exc).__name__, exc)

    if active is not None:
        suffix = "" if last_ids is None else " through " + str(last_ids)
        ranges.append("{}: first {} representatives{}".format(active, count, suffix))
    checked = (
        "Grid coordinates are base-(d+1) ID digits, most significant first, divided by d; "
        "representatives are the lexicographically least sorted distinct ID tuples under "
        "coordinate permutations and independent reflections, visited in lexicographic order. "
        + "; ".join(ranges)
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
