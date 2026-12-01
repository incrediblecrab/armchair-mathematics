```python
import time

DEADLINE = time.monotonic() + 870

import json
from functools import lru_cache
from math import comb
from operator import add


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def count_row(n, kind):
    size = [comb(n, k) for k in range(n + 1)]

    def required(k, v):
        """Least possible preceding count for v faces of degree k."""
        if kind == "L":
            return (v * size[k - 1] + size[k] - 1) // size[k]
        if v == size[k]:
            return size[k - 1]

        # Kruskal-Katona: take the immediate shadow of the binomial
        # expansion. Colex initial segments attain all these bounds at once.
        shadow, ceiling = 0, n
        for j in range(k, 0, -1):
            tick()
            if v == 0:
                break
            lo, hi = j, ceiling
            while lo < hi:
                tick()
                mid = (lo + hi + 1) // 2
                if comb(mid, j) <= v:
                    lo = mid
                else:
                    hi = mid - 1
            shadow += comb(lo, j - 1)
            v -= comb(lo, j)
            ceiling = lo - 1
        return shadow

    top = [0] * (n + 1)
    top[1] = 1  # All singletons, no higher faces.

    def prefixes(k):
        # Descending last count, with a histogram by last full degree.
        # Only one pending item per degree is needed.
        if k == 1:
            yield n, (0, 1)
            return

        previous = prefixes(k - 1)
        item = next(previous, None)
        running = [0] * (k + 1)
        for v in range(size[k], -1, -1):
            tick()
            threshold = required(k, v)
            while item is not None and item[0] >= threshold:
                tick()
                for j, ways in enumerate(item[1]):
                    running[j] += ways
                item = next(previous, None)

            if v == size[k]:
                hist = (0,) * k + (sum(running),)
            else:
                hist = tuple(running)
            if v:
                # Each such prefix has exactly one continuation with top k.
                top[k] += sum(hist)
            yield v, hist

    full_ge = [0] * (n + 1)
    for _, hist in prefixes(n):
        tick()
        for j, ways in enumerate(hist):
            full_ge[j] += ways
    for j in range(n - 1, 0, -1):
        tick()
        full_ge[j] += full_ge[j + 1]
    if sum(top) != full_ge[1] or full_ge[n] != 1:
        raise ArithmeticError("inconsistent degree histograms")

    row = []
    for d in range(n):
        tick()
        # Canonical-pair criterion: top(x) <= fl(y) + d.
        row.append(sum(top[t] * full_ge[max(1, t - d)]
                       for t in range(1, n + 1)))
    return row


def direct_count(n, d, kind):
    """Count distinct output words, not canonical pairs."""
    size = [comb(n, k) for k in range(n + 1)]

    # Subtract the known contributions of degrees 0 and 1 from the sum.
    # This translation preserves cardinality, including at d=0.
    def width(k):
        return size[k] if 2 <= k <= n else 0

    block = 512

    @lru_cache(maxsize=192)
    def caps(k, page):
        # Entry t gives the largest possible next coordinate after t.
        # Every smaller nonnegative next coordinate is possible as well.
        start = page * block
        stop = min(start + block, width(k) + 1)
        if width(k + 1) == 0:
            return (0,) * (stop - start)
        if k == 1:
            return (size[2],)  # The actual singleton count is n.
        if kind == "L":
            return tuple(t * size[k + 1] // size[k] for t in range(start, stop))

        # Construct the S transitions from subset incidence, independently
        # of the shadow arithmetic above. By colex compression it suffices
        # to take the first t k-sets. The permitted (k+1)-sets also form an
        # initial segment. Each becomes permitted when its largest k-facet
        # A is added: the extra vertex can be any vertex below min(A).
        mask = (1 << k) - 1
        allowed = 0
        values = []
        for t in range(stop):
            tick()
            if t >= start:
                values.append(allowed)
            if t + 1 < stop:
                bit = mask & -mask
                allowed += bit.bit_length() - 1
                carry = mask + bit
                mask = carry | (((carry ^ mask) >> 2) // bit)
        return tuple(values)

    def limit(k, z):
        h = k - d
        first, last = max(0, z - width(h)), min(width(k), z)

        # Project ALL splits a+b=z onto the next sum coordinate. Each gives
        # an interval starting at zero, so the union needs only its maximum.
        a = first
        highest = -1
        while a <= last:
            tick()
            b = z - a
            pa, ia = divmod(a, block)
            pb, ib = divmod(b, block)
            xs, ys = caps(k, pa), caps(h, pb)
            m = min(last - a + 1, len(xs) - ia, ib + 1)
            if m == 1:
                local = xs[ia] + ys[ib]
            else:
                local = max(map(add, xs[ia:ia + m],
                                ys[ib + 1 - m:ib + 1][::-1]))
            highest = max(highest, local)
            if a == first:
                # Certify that projected edges can be joined into whole
                # words. Choose the largest possible y at *each* coordinate.
                # From this split the chosen next split is reachable for
                # every w<=ys[ib], and can use x only once next y is full.
                lift = ys[ib]
                if lift == width(h + 1):
                    lift += xs[ia]
            a += m
        if highest != lift:
            raise ArithmeticError("direct projection failed its path-lifting check")
        return highest

    def suffixes(k):
        # Number of distinct suffix words conditional on their first letter z.
        end = width(k) + width(k - d)
        if k == n + d:
            for z in range(end + 1):
                tick()
                yield z, 1
            return

        child = suffixes(k + 1)
        item = next(child, None)
        ways, old = 0, -1
        for z in range(end + 1):
            tick()
            hi = limit(k, z)
            if hi < old:
                raise ArithmeticError("non-nested direct transition intervals")
            while item is not None and item[0] <= hi:
                tick()
                ways += item[1]
                item = next(child, None)
            old = hi
            yield z, ways

    try:
        # After the fixed-coordinate translation, degree 1 is forced to zero.
        return next(suffixes(1))[1]
    finally:
        caps.cache_clear()


def refutation(n, row):
    # Strict reading: a tied minimum is still attained at n-2. Monotone
    # means weakly monotone in either direction. For d>=n-1 the two sets
    # of variable coordinates are disjoint, so the last entry covers the tail.
    s0, l0 = row[n - 2]
    for d in range(n - 1, -1, -1):
        tick()
        s, l = row[d]
        if s * l0 < s0 * l:
            return "smaller_rate", d

    up = down = True
    for d in range(1, n):
        tick()
        a, b = row[d - 1]
        c, e = row[d]
        up = up and a * e <= c * b
        down = down and a * e >= c * b
    if up or down:
        return "monotone_row", "nondecreasing" if up else "nonincreasing"
    return None


def verify(n, row, claim):
    reason, value = claim
    shifts = (sorted((value, n - 2), reverse=True) if reason == "smaller_rate"
              else range(n - 1, -1, -1))
    actual = {}
    for d in shifts:
        tick()
        pair = direct_count(n, d, "S"), direct_count(n, d, "L")
        if pair != row[d] or pair[1] <= 0:
            raise ArithmeticError("direct distinct-sum counts disagree with the search")
        actual[d] = pair

    witness = {"n": n, "reason": reason}
    if reason == "smaller_rate":
        s, l = actual[value]
        sr, lr = actual[n - 2]
        if not s * lr < sr * l:
            raise ArithmeticError("direct rates do not refute the minimum")
        witness.update(d=value, reference_d=n - 2)
    else:
        for d in range(n - 1):
            tick()
            s, l = actual[d]
            t, m = actual[d + 1]
            change = t * l - s * m
            if ((value == "nondecreasing" and change < 0) or
                    (value == "nonincreasing" and change > 0)):
                raise ArithmeticError("direct row is not monotone as claimed")
        witness.update(direction=value, constant_tail_from=n - 1)
    witness["counts"] = [{"d": d, "C_S": actual[d][0], "C_L": actual[d][1]}
                         for d in sorted(actual)]
    return witness


def main():
    last = 7
    pending = False
    witness = None
    status = "none_found"
    note = "No tested row was monotone or had a rate strictly below its value at n-2."
    try:
        for n in range(8, 17):
            tick()
            row = list(zip(count_row(n, "S"), count_row(n, "L")))
            claim = refutation(n, row)
            last = n
            if claim is not None:
                pending = True
                witness = verify(n, row, claim)
                status = "counterexample"
                note = "An independent count of distinct sum vectors verified the refutation."
                break
    except TimeLimit:
        if pending:
            status = "error"
            note = "The wall-time cutoff interrupted direct verification of a candidate."
        else:
            note = "The wall-time cutoff stopped the search after the indicated complete rows."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    checked = (f"Complete rows n=8..{last} inclusive, all integer d=0..n-1 "
               "with d>=n-1 covered by the constant tail"
               if last >= 8 else "No complete rows in the requested extension n=8..16")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
