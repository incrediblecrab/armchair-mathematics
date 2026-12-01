```python
import sys
sys.dont_write_bytecode = True

import time
START = time.monotonic()

import json
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import factorial

RANK = 6
MAX_SIZE = 24
ZERO = (0,) * RANK
deadline = START + 850
verification_deadline = START + 880


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeLimit


def pad(p):
    return p + (0,) * (RANK - len(p))


def partitions(total, floor):
    """Stream partitions in descending lexicographic order, subject to floor."""
    tail = [sum(floor[i:]) for i in range(RANK + 1)]

    def walk(i, left, cap, prefix):
        tick()
        if left < tail[i]:
            return
        if not left:
            yield prefix
            return
        if i == RANK:
            return
        slots = RANK - i
        low = max(floor[i], (left + slots - 1) // slots)
        high = min(cap, left - tail[i + 1])
        for x in range(high, low - 1, -1):
            tick()
            yield from walk(i + 1, left - x, x, prefix + (x,))

    yield from walk(0, total, total, ())


def triples():
    # The empty list is a finite list of positive integers, vacuously.
    # LR symmetry allows swapping the factors. If either does not fit in nu,
    # every stretch is zero. Thus in the fitted length-six sector len(nu)=6.
    for size in range(RANK, MAX_SIZE + 1):
        tick()
        for small in range(size // 2 + 1):
            tick()
            for mu in partitions(small, ZERO):
                tick()
                for lam in partitions(size - small, ZERO):
                    tick()
                    if 2 * small == size and lam < mu:
                        continue
                    floor = tuple(max(1, a, b) for a, b in zip(pad(lam), pad(mu)))
                    for nu in partitions(size, floor):
                        tick()
                        yield lam, mu, nu


def profile(inner, content, outer):
    """Record each nonempty skew row's width and its unshared left width."""
    a = pad(inner)
    m = len(content)
    if any(outer[i + m] > a[i] for i in range(RANK - m)):
        return None  # A column needs more than m distinct letters.
    shape = []
    for i, end in enumerate(outer):
        w = end - a[i]
        if w:
            overlap = max(0, end - a[i - 1]) if i else 0
            shape.append((w, w - overlap))
    r = len(shape)
    if m > r:
        return None

    # In nonempty row i (one-based), the lattice word allows letters <= i.
    # Each row has fixed sum, and the final row is forced by the content.
    # Thus F(N)=O(N**d): each of these d free counts has O(N) choices.
    # Since F is a polynomial, d is a rigorous degree bound, at most ten.
    d = sum(min(i, m) - 1 for i in range(1, r))
    return d, sum(content), tuple(shape), content


@lru_cache(maxsize=16384)
def row_count(shape, goal, used, above):
    tick()
    w, gap = shape[0]
    m = len(goal)
    rem = tuple(g - u for g, u in zip(goal, used))
    rem_prefix = tuple(accumulate(rem))

    # The copies of letter j are read before any j-1 in this row.
    hi = (rem[0],) + tuple(
        min(rem[j], used[j - 1] - used[j]) for j in range(1, m)
    )
    # If q entries here are <= j, the overlapping portion of those entries
    # must lie below entries < j. The overlap starts at the upper row's left.
    col = tuple(gap + p for p in (0,) + tuple(accumulate(above[:-1])))
    if len(shape) == 1:
        return int(rem_prefix[-1] == w
                   and all(x <= h for x, h in zip(rem, hi))
                   and all(p <= c for p, c in zip(rem_prefix, col)))

    pair = len(shape) == 2
    lo = [0] * m
    if pair:
        # The final row is forced. Its lattice constraints give lower bounds
        # on how many copies of each predecessor must be used by this row.
        for j in range(m - 1):
            lo[j] = max(0, goal[j + 1] - used[j])
    if any(l > h for l, h in zip(lo, hi)) or not sum(lo) <= w <= sum(hi):
        return 0

    tail_lo = [sum(lo[j:]) for j in range(m + 1)]
    tail_hi = [sum(hi[j:]) for j in range(m + 1)]

    def bounds(j, p):
        # p and q are the row prefix sums before and after letter j.
        return (max(p + lo[j], w - tail_hi[j + 1]),
                min(p + hi[j], w - tail_lo[j + 1], col[j]))

    if pair:
        # The final row's column constraint is
        # rem_prefix[j] - q <= final_gap + p. Only p is needed as DP state.
        cur = [1] + [0] * w
        final_gap = shape[1][1]
        for j in range(m):
            tick()
            delta = [0] * (w + 2)
            for p, ways in enumerate(cur):
                tick()
                if ways:
                    low, high = bounds(j, p)
                    low = max(low, rem_prefix[j] - final_gap - p)
                    if low <= high:
                        delta[low] += ways
                        delta[high + 1] -= ways
            cur = list(accumulate(delta[:-1]))
        return cur[w]

    rest = shape[1:]
    disjoint = rest[0][0] == rest[0][1]

    def fill(j, p, row):
        tick()
        if j == m:
            new_used = tuple(u + x for u, x in zip(used, row))
            return row_count(rest, goal, new_used, (0,) * m if disjoint else row)
        low, high = bounds(j, p)
        ans = 0
        for q in range(low, high + 1):
            tick()
            ans += fill(j + 1, q, row + (q - p,))
        return ans

    return fill(0, 0, ())


SCALE = factorial(10)


def newton_basis():
    # SCALE times binom(N-1,k), stored in ascending ORDINARY powers of N.
    result = []
    poly = [1]
    for k in range(11):
        result.append(tuple(x * (SCALE // factorial(k)) for x in poly))
        poly = [a - (k + 1) * b for a, b in zip([0] + poly, poly + [0])]
    return result


BASIS = newton_basis()


@lru_cache(maxsize=32768)
def negative_coefficient(d, shape, content):
    values = []
    zero = (0,) * len(content)
    # Use 1,...,11 in degree ten; a smaller proved bound needs fewer samples.
    # In particular, never assume a value at N=0.
    for n in range(1, d + 2):
        tick()
        stretched = tuple((n * w, n * gap) for w, gap in shape)
        value = row_count(stretched, tuple(n * x for x in content), zero, zero)
        if n == 1 and value == 0:
            return None  # LR saturation: no positive multiple can be nonzero.
        values.append(value)

    nums = [0] * (d + 1)
    for k in range(d + 1):
        tick()
        for j, b in enumerate(BASIS[k]):
            nums[j] += values[0] * b
        values = [b - a for a, b in zip(values, values[1:])]
    return next(((j, x) for j, x in enumerate(nums) if x < 0), None)


def inspect(lam, mu, nu):
    if not mu:
        return None  # Fit and equal size force lam == nu; F is identically 1.
    p = profile(lam, mu, nu)
    if p is None:
        return None
    q = profile(mu, lam, nu) if lam != mu else p
    if q is None:
        return None
    d, _, shape, content = min(p, q)
    return negative_coefficient(d, shape, content)


def direct_count(n, lam, mu, nu):
    """Independent literal cell-filling count on the original stretched diagrams."""
    target = tuple(n * x for x in mu)
    cells = []
    last = {}
    for r, width in enumerate(nu):
        tick()
        start = n * lam[r] if r < len(lam) else 0
        for c in range(n * width - 1, start - 1, -1):
            tick()
            last[c] = len(cells)
            cells.append((r, c))

    @lru_cache(maxsize=8192)
    def visit(i, left, tops, right):
        tick()
        if i == len(cells):
            return int(not any(left))
        r, c = cells[i]
        ans = 0
        for v in range(tops[c] + 1, right + 1):
            tick()
            j = v - 1
            if not left[j]:
                continue
            if j and target[j] - left[j] >= target[j - 1] - left[j - 1]:
                continue
            remain = left[:j] + (left[j] - 1,) + left[j + 1:]
            # Forget a column only when no future box can inspect it.
            top = 0 if last[c] == i else v
            frontier = tops[:c] + (top,) + tops[c + 1:]
            same_row = i + 1 < len(cells) and cells[i + 1][0] == r
            ans += visit(i + 1, remain, frontier, v if same_row else len(mu))
        return ans

    try:
        return visit(0, target, (0,) * (n * nu[0]), len(mu))
    finally:
        visit.cache_clear()


def verify(lam, mu, nu, j, numerator):
    def partition(p):
        return (all(type(x) is int and x > 0 for x in p)
                and all(a >= b for a, b in zip(p, p[1:])))

    if not (all(partition(p) for p in (lam, mu, nu))
            and max(map(len, (lam, mu, nu))) == len(nu) == 6
            and sum(lam) + sum(mu) == sum(nu) <= MAX_SIZE
            and all(a <= b for a, b in zip(lam, nu))
            and all(a <= b for a, b in zip(mu, nu))
            and 0 <= j <= 10):
        raise ArithmeticError("candidate outside the search domain")

    values = []
    for n in range(1, 12):
        tick()
        values.append(direct_count(n, lam, mu, nu))

    # Independent interpolation: solve the full ordinary-power Vandermonde
    # system over Q. Its leading principal minors are all nonzero.
    matrix = [[Fraction(n ** k) for k in range(11)] + [Fraction(v)]
              for n, v in enumerate(values, 1)]
    for k in range(11):
        tick()
        pivot = matrix[k][k]
        matrix[k] = [x / pivot for x in matrix[k]]
        for r in range(11):
            tick()
            if r != k:
                factor = matrix[r][k]
                matrix[r] = [x - factor * y for x, y in zip(matrix[r], matrix[k])]
    coeff = matrix[j][-1]
    if coeff >= 0 or coeff * SCALE != numerator:
        raise ArithmeticError("independent coefficient verification disagreed")
    return {"lambda": lam, "mu": mu, "nu": nu, "exponent": j,
            "coefficient": str(coeff), "counts_at_1_through_11": values}


def main():
    global deadline
    count, last = 0, None
    verifying = False
    status, witness = "none_found", None
    try:
        for lam, mu, nu in triples():
            tick()
            bad = inspect(lam, mu, nu)
            if bad is not None:
                verifying = True
                deadline = verification_deadline
                witness = verify(lam, mu, nu, *bad)
                status = "counterexample"
                note = "An independent cell-by-cell count verified the negative ordinary-power coefficient."
            count += 1
            last = (lam, mu, nu)
            if witness is not None:
                break
        else:
            note = "The entire stated range has no negative ordinary-power coefficient."
    except TimeLimit:
        if verifying:
            status = "error"
            note = "Direct verification timed out, so no unverified witness is reported."
        else:
            note = "The wall-time cutoff ended the search at the stated prefix."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    checked = (
        f"First {count} fitted triples with 6 <= |nu| <= 24, len(nu)=6, "
        "|lambda|+|mu|=|nu|, both factors contained in nu, and "
        "(|mu|,mu) <= (|lambda|,lambda); ordered by |nu| then |mu| ascending, "
        "then mu, lambda, nu in descending lexicographic order"
    )
    if last is not None:
        checked += "; last inclusive [lambda,mu,nu]=" + json.dumps(last, separators=(",", ":"))
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
