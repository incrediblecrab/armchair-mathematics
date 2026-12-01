```python
#!/usr/bin/env python3
import time

DEADLINE = time.monotonic() + 875  # Leave time for unwinding and emitting JSON.

import sys
sys.dont_write_bytecode = True

import json
from fractions import Fraction
from math import isqrt


class TimedOut(Exception):
    pass


class FoundCandidate(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimedOut


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def arcs(rows):
    return [[u, v] for u, row in enumerate(rows)
            for v in range(len(rows)) if row & (1 << v)]


def trees(rows):
    """Directed matrix-tree theorem, root 0, fraction-free Bareiss elimination."""
    n = len(rows)
    a = [[pop(rows[u]) if u == v else -((rows[u] >> v) & 1)
          for v in range(1, n)] for u in range(1, n)]
    sign, previous = 1, 1
    for j in range(n - 2):
        tick()
        h = next((h for h in range(j, n - 1) if a[h][j]), None)
        if h is None:
            return 0
        if h != j:
            a[h], a[j] = a[j], a[h]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n - 1):
            tick()
            t = a[i][j]
            for h in range(j + 1, n - 1):
                a[i][h] = (pivot * a[i][h] - t * a[j][h]) // previous
            a[i][j] = 0
        previous = pivot
    return sign * a[-1][-1]


def inspect(n, edges, every_root):
    """Independent check from arcs, using sets and rational Gaussian elimination."""
    require(n >= 5 and n % 4 == 1, "order outside the conjecture")
    d, k = n // 2, n // 4
    out = [set() for _ in range(n)]
    for u, v in edges:
        tick()
        require(0 <= u < n and 0 <= v < n and u != v, "invalid endpoint")
        require(v not in out[u] and u not in out[v], "repeated unordered pair")
        out[u].add(v)
    require(all(len(s) == d for s in out), "incorrect outdegree")
    bad = None
    for u in range(n):
        tick()
        for v in range(u + 1, n):
            require((v in out[u]) != (u in out[v]), "not a tournament")
            common = out[u].intersection(out[v])
            if bad is None and len(common) not in (k - 1, k):
                bad = {"pair": [u, v], "common_outneighbors": sorted(common)}

    value = None
    for root in (range(n) if every_root else (0,)):
        tick()
        vertices = [v for v in range(n) if v != root]
        a = [[Fraction(len(out[u]) if u == v else -int(v in out[u]))
              for v in vertices] for u in vertices]
        det = Fraction(1)
        for j in range(n - 1):
            tick()
            p = next((i for i in range(j, n - 1) if a[i][j]), None)
            if p is None:
                det = Fraction(0)
                break
            if p != j:
                a[j], a[p] = a[p], a[j]
                det = -det
            det *= a[j][j]
            for i in range(j + 1, n - 1):
                tick()
                if a[i][j]:
                    f = a[i][j] / a[j][j]
                    for h in range(j + 1, n - 1):
                        a[i][h] -= f * a[j][h]
                    a[i][j] = 0
        require(det.denominator == 1 and det > 0, "invalid tree cofactor")
        require(value is None or value == det, "root counts disagree")
        value = int(det)
    return value, bad


def loss(c, k):
    t = c - k
    return t * (t + 1) // 2  # Nonnegative; zero precisely at k-1 and k.


def upper(n, penalty):
    """Rigorous upper bound on the rooted count at this or any larger penalty."""
    # For S=A-A^t, write its eigenvalues on 1-perp as +/-i sqrt(x_j).
    # There are m pairs (including zero pairs), sum x_j=mn, and the rooted
    # count is prod(n^2+x_j)/(n*4^m), by the matrix-tree theorem.
    # SS^t-(nI-J) has diagonal zero and off-diagonal 4(c-k)+2, because the
    # common in- and out-neighbor counts agree. Its squared Frobenius norm
    # gives sum_j (x_j-n)^2 = 2n(n-1) + 32 sum_{u<v} loss(c_uv,k).
    #
    # For m nonnegative numbers of mean M and given positive squared
    # deviation V, the maximum product is at (M-q,...,M-q,M+(m-1)q),
    # q^2=V/[m(m-1)]. Indeed, at a positive maximum, Lagrange multipliers
    # for the sum of logs give 1/z=a+b*z, hence two distinct values s<l.
    # If l occurred twice, the tangent exchanging these two entries would
    # have positive constrained second derivative: -1/l^2-b>0 since
    # b=-1/(s*l). A boundary product is zero. The bound decreases with q,
    # so rounding q DOWN gives a rigorous rational upper bound.
    m = n // 2
    scale = 1 << 40
    v = 2 * n * (n - 1) + 32 * penalty
    q = isqrt(v * scale * scale // (m * (m - 1)))
    mean = n * (n + 1) * scale
    if q >= mean:
        return 0
    return ((mean - q) ** (m - 1) * (mean + (m - 1) * q)
            // (n * (4 * scale) ** m))


def canonical(rows):
    """Is this the lexicographically greatest row-major adjacency in its orbit?"""
    n = len(rows)

    def has_greater(cells, prefix):
        tick()
        i = len(prefix)
        if i == n:
            return False
        choices = cells[0]
        while choices:
            tick()
            v = choices & -choices
            choices ^= v
            r = rows[v.bit_length() - 1]
            word = sum(1 << j for j, p in enumerate(prefix) if r & p)
            pos, child = i + 1, []
            for block in cells:
                block &= ~v
                ones = block & r
                zeros = block ^ ones
                if ones:
                    child.append(ones)
                if zeros:
                    child.append(zeros)
                word |= ((1 << pop(ones)) - 1) << pos
                pos += pop(block)
            diff = word ^ rows[i]
            if diff:
                if word & (diff & -diff):  # Column zero compares first.
                    return True
            elif has_greater(child, prefix + (v,)):
                return True
        return False

    return not has_greater([(1 << n) - 1], ())


def cover(n, budget, visit, stats):
    """Stream normalized regular tournaments with total pair loss <= budget."""
    m, k = n // 2, n // 4
    rows = []
    stats.update(budget=budget, closed=0, last_closed=None, complete=False)

    def walk(cells, spent):
        tick()
        i = len(rows)
        if i == n:
            visit(rows, spent)
        else:
            # Cells are contiguous future vertices with identical columns
            # on past rows. Their wins against past vertices are known.
            # Inside each cell label outneighbors of the pivot first. This
            # removes only relabelings; every isomorphism class is covered.
            s, w = cells[0]
            groups = (((s - 1, w),) if s > 1 else ()) + cells[1:]
            base = sum(1 << j for j, r in enumerate(rows) if not (r >> i) & 1)

            def fill(g, pos, need, row, newcells):
                tick()
                left = n - pos
                if not 0 <= need <= left:
                    return
                lb = spent
                for r in rows:
                    have = pop(row & r)
                    eligible = pop(r >> pos)
                    low = have + max(0, need - (left - eligible))
                    high = have + min(need, eligible)
                    if high < k - 1:
                        lb += loss(high, k)
                    elif low > k:
                        lb += loss(low, k)
                    if lb > budget:
                        return
                if g == len(groups):
                    rows.append(row)
                    walk(newcells, lb)  # No undecided entries: lb is exact.
                    rows.pop()
                    return
                size, wins = groups[g]
                free = n - 1 - i
                if wins > m or wins + free < m:
                    return
                lo = max(0, need - (left - size))
                hi = min(size, need)
                if wins == m:
                    lo = size
                if wins + free == m:
                    hi = 0
                for a in range(lo, hi + 1):
                    tick()
                    extra = ((a, wins),) if a else ()
                    if a < size:
                        extra += ((size - a, wins + 1),)
                    fill(g + 1, pos + size, need - a,
                         row | (((1 << a) - 1) << pos), newcells + extra)

            fill(0, i + 1, m - pop(base), base, ())
        stats["closed"] += 1
        stats["last_closed"] = rows.copy()

    walk(((n, 0),), 0)
    stats["complete"] = True


def verify_cover(n, progress):
    """Independent exhaustive replay for the upper-bound part of a witness."""
    k, m = n // 4, n // 2
    counts, maxima = [0, 0], [None, None]
    # Normalize row zero, then try weight-m bit rows, not cell allocations.
    rows = [((1 << m) - 1) << 1]
    progress["verified_normalized_leaves"] = 0

    def rec():
        tick()
        i = len(rows)
        if i == n:
            count, bad = inspect(n, arcs(rows), False)
            require(bad is None, "replay accepted a non-NDR leaf")
            j = pop(rows[0] & rows[1]) - (k - 1)
            counts[j] += 1
            if maxima[j] is None or count > maxima[j]:
                maxima[j] = count
            progress["verified_normalized_leaves"] += 1
            return
        fixed, differences = 0, 0
        for j, r in enumerate(rows):
            if not (r & (1 << i)):
                fixed |= 1 << j
            differences |= r ^ (r >> 1)
        length, need = n - i - 1, m - pop(fixed)
        if not 0 <= need <= length:
            return
        same = (~differences) >> (i + 1)
        x = (1 << need) - 1
        while x < (1 << length):
            tick()
            # For adjacent future columns with identical past, forbid 01.
            if not ((x >> 1) & ~x & same):
                r = fixed | (x << (i + 1))
                if all(pop(r & p) in (k - 1, k) for p in rows):
                    rows.append(r)
                    rec()
                    rows.pop()
            if not x:
                break
            bit = x & -x
            y = x + bit
            x = y | (((x ^ y) // bit) >> 2)

    rec()
    return counts, maxima


def search(n, log):
    m, k = n // 2, n // 4
    best = [None, None]  # Best seeds by class: NDR, non-NDR.
    bad_upper = upper(n, 1)

    def seed(rows, p):
        j = int(p != 0)
        if best[j] is None or upper(n, p) > best[j][0]:
            count = trees(rows)
            if best[j] is None or count > best[j][0]:
                best[j] = (count, tuple(rows))

    def separated():
        return best[0] is not None and best[0][0] > bad_upper

    # Cheap noncirculant seeds: delete 0,1 from the prime Paley tournament
    # of order n+2, and repair the degrees by each available directed matching.
    q = n + 2
    log.update(paley_matchings_done=0, cyclic_masks_done=0)
    if all(q % j for j in range(2, isqrt(q) + 1)):
        squares = {j * j % q for j in range(1, q)}
        r = [sum(1 << v for v in range(n) if (v - u) % q in squares)
             for u in range(n)]  # Labels shifted by -2 after the deletion.
        high = [u for u in range(n) if pop(r[u]) == m + 1]
        low = sum(1 << v for v in range(n) if pop(r[v]) == m - 1)
        require(pop(low) == len(high) and all(abs(pop(x) - m) <= 1 for x in r),
                "incorrect Paley degree partition")

        def match(i, available):
            tick()
            if i == len(high):
                p = sum(loss(pop(r[u] & r[v]), k)
                        for u in range(n) for v in range(u))
                seed(r, p)
                log["paley_matchings_done"] += 1
                return
            u = high[i]
            choices = r[u] & available
            while choices:
                tick()
                b = choices & -choices
                choices ^= b
                v = b.bit_length() - 1
                r[u] ^= b
                r[v] ^= 1 << u
                match(i + 1, available ^ b)
                r[v] ^= 1 << u
                r[u] ^= b

        match(0, low)
        log["paley_complete"] = True

    mask = (1 << n) - 1
    for t in range(1 << m):
        tick()
        if separated():
            break
        r = sum(1 << (n - j if t & (1 << (j - 1)) else j)
                for j in range(1, m + 1))
        rows = [((r << u) & mask) | (r >> (n - u)) for u in range(n)]
        p = n * sum(loss(pop(r & rows[j]), k) for j in range(1, m + 1))
        seed(rows, p)
        log["cyclic_masks_done"] = t + 1

    def clear_by_bound(attainer):
        count, bad = inspect(n, arcs(attainer[1]), False)
        require(bad is None and count == attainer[0] and count > bad_upper,
                "failed strict separation check")
        log.update(all_regular_covered=True, non_NDR_upper=bad_upper,
                   separating_NDR_count=count, separating_NDR_rows=attainer[1])

    if separated():
        clear_by_bound(best[0])
        return None

    stats = log["NDR_DFS"] = {"normalized_by_overlap": [0, 0], "classes": 0}
    champion = None

    def ndr_leaf(rows, p):
        nonlocal champion
        require(p == 0, "positive penalty in NDR enumeration")
        if canonical(rows):
            c = trees(rows)
            stats["classes"] += 1
            if champion is None or c > champion[0]:
                champion = (c, tuple(rows))
            if c > bad_upper:
                raise FoundCandidate
        stats["normalized_by_overlap"][pop(rows[0] & rows[1]) - (k - 1)] += 1

    try:
        cover(n, 0, ndr_leaf, stats)
    except FoundCandidate:
        clear_by_bound(champion)
        return None

    B = None if champion is None else champion[0]
    log["exact_NDR_max"] = B
    require(best[0] is None or (B is not None and B >= best[0][0]),
            "NDR census missed a seed")
    candidate = best[1]
    if candidate is None or (B is not None and candidate[0] < B):
        require(B is not None, "missing regular non-NDR seed for the empty case")
        # Invert the monotone upper bound. In particular we need not visit
        # wildly irregular overlap profiles in the non-NDR phase.
        lo, hi = 0, n * (n - 1) // 2 * (k * (k + 1) // 2) + 1
        while hi - lo > 1:
            tick()
            mid = (lo + hi) // 2
            if upper(n, mid) >= B:
                lo = mid
            else:
                hi = mid
        candidate = None

        def rival(rows, p):
            nonlocal candidate
            if p:
                count = trees(rows)
                if count >= B:
                    candidate = (count, tuple(rows))
                    raise FoundCandidate

        try:
            cover(n, lo, rival, log.setdefault("rival_DFS", {}))
        except FoundCandidate:
            pass
        if candidate is None:
            log["all_regular_covered"] = True
            return None

    # Strict reading: global maximum over ALL regular tournaments, every
    # maximizing tie included. A separating witness need not itself be a
    # maximizer: if beaten, every tournament beating it is also non-NDR.
    edges = arcs(candidate[1])
    c, bad = inspect(n, edges, True)
    require(c == candidate[0] and bad is not None, "invalid separating witness")
    attainer_edges = None
    if champion is not None:
        attainer_edges = arcs(champion[1])
        check, violation = inspect(n, attainer_edges, True)
        require(check == B and violation is None, "invalid NDR attainer")

    counts, maxima = verify_cover(n, log)
    replay_B = max((x for x in maxima if x is not None), default=None)
    require(counts == stats["normalized_by_overlap"] and B == replay_B,
            "independent exhaustive NDR replay disagrees")
    require(B is None or c >= B, "witness fails the global comparison")
    tick()
    return {
        "n": n, "k": k, "arcs": edges, "root": 0, "rooted_count": c, **bad,
        "B_certificate": {
            "B": B, "attaining_arcs": attainer_edges,
            "type": "exhaustive replay, with null maximum for an empty class",
            "cover": ("Use labels 0 through n-1 and root 0 beating 1 through 2k; "
                      "in row i, order the remaining columns j>i with identical "
                      "past column vectors with ones before zeros within each block. "
                      "Enumerate rows of weight 2k consistent with previous arcs, "
                      "retaining overlap k-1 or k with every previous row."),
            "partition_by_overlap_of_0_and_1": [k - 1, k],
            "normalized_leaf_counts": counts, "partition_maxima": maxima,
            "isomorphism_classes": stats["classes"],
        },
    }


def main():
    logs, witness = [], None
    status, note = "none_found", "No counterexample occurs in the covered range."
    try:
        # Fixed caps keep even the replay and its progress records small.
        for n in range(21, 34, 4):
            tick()
            log = {"n": n}
            logs.append(log)
            witness = search(n, log)
            if witness is not None:
                status = "counterexample"
                note = ("The verified non-NDR tournament rules out an exclusively "
                        "NDR set of global maximizers at this order.")
                break
    except TimedOut:
        status, witness = "none_found", None
        note = "The time limit stopped the search without an independently certified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Search failed with {}: {}.".format(type(exc).__name__, exc)

    checked = (
        "Beyond the reported orders, in ascending n; Paley counts are completed "
        "matchings in lexicographic order of low partners for increasing high vertices; "
        "cyclic masks cover [0,cyclic_masks_done), bit j-1 selecting -j instead of +j. "
        "DFS closed counts are initial postorder prefixes with allocations ascending "
        "in each cell; last_closed gives the row masks of the last finished subtree "
        "(bit v denotes an arc to v). Only all_regular_covered asserts a whole-order "
        "exclusion. Records: " + json.dumps(logs, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
