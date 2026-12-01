```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 895

import heapq
import json
from fractions import Fraction
from functools import lru_cache


DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz"


class SliceExpired(Exception):
    pass


class Candidate(Exception):
    pass


def search(n, D, deadline):
    # D is the exact largest off-diagonal entry. Relabel its endpoints 0,1.
    # Strict reading: only the stated constraints apply; no tree, parity,
    # four-point, or other realizability condition is imposed.
    path = []
    a = [[0] * n for _ in range(n)]

    def prefix():
        return "".join(DIGITS[x] for x in path)

    def poll():
        if time.monotonic() >= deadline:
            raise SliceExpired(prefix())

    # Scale by 2**D rather than 2**(n-1); all weights are still integers.
    q = [0] * 3 + [1 << (D - d) for d in range(3, D + 1)]
    w = [d * x for d, x in enumerate(q)]
    biggest = q[3]
    row_target = 1 << (D - 1)
    moment_target = (2 * n - 3) << D  # Sum over both orientations.

    @lru_cache(maxsize=8192)
    def envelope(k, s):
        """Exact moment extrema for k unrestricted remaining entries of mass s."""
        if s < k or s > k * biggest:
            return None

        # Merge equal coins up to 'biggest'. The resulting multiset is unique:
        # maximal coins plus the binary expansion of the remainder. Every
        # feasible multiset is obtained from it by splitting coins in half.
        count, r = divmod(s, biggest)
        cost = 3 * count * biggest
        roots = [biggest] * count if biggest > 1 else []
        while r:
            poll()
            x = r & -r
            r -= x
            count += 1
            cost += (D + 1 - x.bit_length()) * x
            if x > 1:
                roots.append(x)
        if count > k:
            return None
        if count == k:
            return cost, cost

        # Splitting x costs exactly x in moment and adds one entry. Largest
        # first maximizes cost since descendants are smaller. For the minimum,
        # let x be the smallest splittable root. If an optimum leaves it intact
        # but splits another node of size x, move that refinement to this root.
        # Otherwise all its splits are larger (a smaller split would have a
        # split ancestor of size x); replace its last split by splitting x.
        def extremum(sign):
            heap = [sign * x for x in roots]
            heapq.heapify(heap)
            value = cost
            for _ in range(k - count):
                poll()
                x = sign * heapq.heappop(heap)
                value += x
                if x > 2:
                    child = sign * (x // 2)
                    heapq.heappush(heap, child)
                    heapq.heappush(heap, child)
            return value

        return extremum(1), extremum(-1)

    remaining = [row_target] * n

    def row(i, previous, ties, low, high, goal):
        poll()
        if i == n - 1:
            if (low, high, goal) != (0, 0, 0):
                raise ArithmeticError("inconsistent terminal moment bounds")
            raise Candidate(prefix())

        # Intersect the interval for every future edge with all three
        # inequalities involving the most recently completed vertex.
        domains = [None] * n
        min_mass = [0] * n
        max_mass = [0] * n
        for u in range(i, n - 1):
            poll()
            line = domains[u] = [None] * n
            for v in range(u + 1, n):
                poll()
                if previous is None:
                    lo, hi = (D if (u, v) == (0, 1) else 3), D
                else:
                    lo, hi = previous[u][v]
                    x, y = a[i - 1][u], a[i - 1][v]
                    lo = max(lo, 2 + abs(x - y))
                    hi = min(hi, x + y - 2)
                if lo > hi:
                    return
                line[v] = lo, hi
                min_mass[u] += q[hi]
                min_mass[v] += q[hi]
                max_mass[u] += q[lo]
                max_mass[v] += q[lo]

        for u in range(i, n):
            poll()
            if not min_mass[u] <= remaining[u] <= max_mass[u]:
                return

        suffix_min = [0] * (n + 1)
        suffix_max = [0] * (n + 1)
        for j in range(n - 1, i, -1):
            poll()
            lo, hi = domains[i][j]
            suffix_min[j] = suffix_min[j + 1] + q[hi]
            suffix_max[j] = suffix_max[j + 1] + q[lo]
            if i and j > i + 1 and a[i - 1][j] != a[i - 1][j - 1]:
                ties &= ~(1 << j)

        def edge(j, low, high, goal):
            if j == n:
                row(i + 1, domains, ties, low, high, goal)
                return

            lo, hi = domains[i][j]
            other_min = min_mass[j] - q[hi]
            other_max = max_mass[j] - q[lo]
            if j > i + 1 and ties & (1 << j):
                # These consecutive unpinned vertices have identical earlier
                # columns, so their order in this row is free up to relabeling.
                lo = max(lo, a[i][j - 1])

            si, sj = remaining[i], remaining[j]
            bi, bj = bounds[i], bounds[j]
            rest_low = low - bi[0] - bj[0]
            rest_high = high - bi[1] - bj[1]

            for d in range(lo, hi + 1):
                path.append(d)
                try:
                    poll()
                    ri, rj = si - q[d], sj - q[d]
                    if not suffix_min[j + 1] <= ri <= suffix_max[j + 1]:
                        continue
                    if not other_min <= rj <= other_max:
                        continue
                    ei = envelope(n - j - 1, ri)
                    if ei is None:
                        continue
                    ej = envelope(n - i - 2, rj)
                    if ej is None:
                        continue
                    new_low = rest_low + ei[0] + ej[0]
                    new_high = rest_high + ei[1] + ej[1]
                    new_goal = goal - 2 * w[d]
                    if not new_low <= new_goal <= new_high:
                        continue

                    a[i][j] = a[j][i] = d
                    remaining[i], remaining[j] = ri, rj
                    bounds[i], bounds[j] = ei, ej
                    edge(j + 1, new_low, new_high, new_goal)
                    remaining[i], remaining[j] = si, sj
                    bounds[i], bounds[j] = bi, bj
                finally:
                    path.pop()

        edge(i + 1, low, high, goal)

    try:
        poll()
        initial = envelope(n - 1, row_target)
        if initial is not None:
            low, high = n * initial[0], n * initial[1]
            if low <= moment_target <= high:
                bounds = [initial] * n
                # Bit j ties columns j-1 and j. Vertex 1 is pinned, so
                # initially only j >= 3 can be tied to its predecessor.
                row(0, None, (1 << n) - 8, low, high, moment_target)
        return "*", None
    except SliceExpired as exc:
        return "@" + exc.args[0], None
    except Candidate as exc:
        return "@" + exc.args[0], a
    finally:
        envelope.cache_clear()


def verify(matrix):
    """Independent check from the definition, without scaled search weights."""
    def poll():
        if time.monotonic() >= VERIFY_END:
            raise TimeoutError("independent verification exceeded its deadline")

    n = len(matrix)
    if n < 3:
        raise ValueError("matrix order below three")
    for r in matrix:
        poll()
        if len(r) != n:
            raise ValueError("matrix is not square")

    upper_moment = Fraction(0)
    for i in range(n):
        poll()
        mass = Fraction(0)
        for j in range(n):
            poll()
            d = matrix[i][j]
            if type(d) is not int or d != matrix[j][i]:
                raise ValueError("matrix is not symmetric and integral")
            if i == j:
                if d != 0:
                    raise ValueError("nonzero diagonal")
                continue
            if not 2 <= d <= n - 1:
                raise ValueError("entry outside the conjectured domain")
            if d == 2:
                raise ValueError("candidate contains a cherry")
            p = Fraction(1, 2 ** d)
            mass += p
            if i < j:
                upper_moment += d * p
            for k in range(n):
                poll()
                if k != i and k != j and matrix[i][k] + matrix[k][j] - d < 2:
                    raise ValueError("strong triangle inequality failed")
        if mass != Fraction(1, 2):
            raise ValueError("row mass equality failed")
    if upper_moment != n - Fraction(3, 2):
        raise ValueError("upper-triangle moment equality failed")


def main():
    records = []
    status, witness = "none_found", None
    note = "No counterexample was found in the certified ranges."
    try:
        # Start immediately beyond the exhaustive evidence and include n=25,
        # beyond even the reported heuristic sizes. Slice by increasing n and
        # then increasing exact maximum so one hard slice cannot starve the rest.
        for n in range(16, 26):
            now = time.monotonic()
            if now >= SEARCH_END:
                break
            size_end = now + (SEARCH_END - now) / (26 - n)
            tokens = []
            records.append((n, tokens))
            for D in range(3, n):
                now = time.monotonic()
                if now >= size_end:
                    break
                deadline = now + (size_end - now) / (n - D)
                token, matrix = search(n, D, deadline)
                tokens.append(token)
                if matrix is not None:
                    verify(matrix)
                    tokens[-1] = "!" + token[1:]
                    witness = {"n": n, "tau": matrix}
                    status = "counterexample"
                    note = "Independent rational and ordered-triple checks confirm a cherry-free counterexample."
                    break
            if witness is not None:
                break
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        "For each n, successive tokens correspond to exact maximum D=3,4,...,n-1; "
        "omitted slices are not claimed. Entries range from 3 to D. Up to relabeling, "
        "tau[0,1]=D and in each row unpinned future vertices with identical earlier "
        "column prefixes are ordered by nondecreasing entry. Read the strict upper "
        "triangle in row-major order. * exhausts the slice; @s exhausts all such "
        "triangles whose first len(s) entries are lexicographically below s "
        "(one base-36 digit per entry); !s additionally verifies s itself. "
        + "; ".join(f"n={n}: {' '.join(tokens)}" for n, tokens in records)
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
