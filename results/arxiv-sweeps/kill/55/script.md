```python
from time import monotonic

START = monotonic()

import json
from functools import lru_cache
from math import comb, factorial, isqrt

LO, HI = 23, 30  # Size means |lambda|, the larger partition.
MAX_ROWS = (isqrt(8 * HI + 1) - 1) // 2
FACT = tuple(factorial(k) for k in range(HI + 1))
deadline = START + 850  # Reserve time for independent verification.


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


@lru_cache(maxsize=8192)
def wide(p):
    # For fixed t and fixed t-th selected row, the dominance gap is
    # minimized by taking the immediately preceding t-1 rows and ALL
    # subsequent rows: the former contribute max(w-t,0), the latter
    # -min(w,t). Thus testing every suffix tests every subsequence.
    # For t >= the subsequence length, the inequality is automatic.
    for k in range(len(p)):
        tail = p[k:]
        lhs = 0
        for t, w in enumerate(tail[:-1], 1):
            tick()
            lhs += w
            if lhs < sum(min(t, x) for x in tail):
                return False
    return True


def shapes(n, h, score):
    # Generate bottom-to-top in increasing reverse-lexicographic-key order.
    # Wideness at t=1 on the suffix starting at row r forces w_r >= h-r+1.
    rev = []

    def build(r, left, score_left, lower):
        tick()
        if r == 2:
            if score_left == 0:
                for b in range(max(lower, h - 1), min(left // 2, left - h) + 1):
                    tick()
                    yield (left - b, b) + tuple(reversed(rev))
            return
        weight = 2 * r - 5
        low = max(lower, h - r + 1)
        high = min(left // r, score_left // weight)
        if r == 3:
            low = max(low, score_left)  # Last score coefficient is one.
        for w in range(low, high + 1):
            tick()
            rev.append(w)
            yield from build(r - 1, left - w, score_left - weight * w, w)
            rev.pop()

    yield from build(h, n, score, 1)


def cases():
    # Cheap cores first. Columns of height <= 2 are counted analytically.
    # The score sums (height-2)^2 over taller columns, charging more for
    # greater branching. Equivalently it is sum_{r>=3} (2*r-5)*w_r.
    max_score = sum((2*r - 5) * (HI // r) for r in range(3, MAX_ROWS + 1))
    for score in range(1, max_score + 1):
        for n in range(LO, HI + 1):
            for h in range(3, MAX_ROWS + 1):
                tick()
                if h * (h + 1) // 2 > n:
                    break
                for lam in shapes(n, h, score):
                    tick()
                    if not wide(lam):
                        continue
                    # Strict reading: change one indexed row without sorting
                    # or deleting rows. The last row is filled, not changed.
                    # Row 1 needs no search: append the new symbol in a new
                    # column to inject its old fillings into its new fillings.
                    for k in range(1, h - 1):
                        tick()
                        if lam[k] == lam[k + 1]:
                            continue
                        mu = lam[:k] + (lam[k] - 1,) + lam[k + 1:]
                        if wide(mu):
                            yield score, lam, mu, k + 1


@lru_cache(maxsize=200_000)
def completions(state):
    tick()
    # At a column boundary, each symbol has a mask of rows still needing
    # it. Symbols are labelled, but relabelling gives the same completion
    # count, so the memo key is the sorted multiset of nonzero masks.
    h = state[-1].bit_length() if state else 0
    if h <= 2:
        shared = state.count(3)
        a = state.count(1) + shared
        b = state.count(2) + shared
        # Fix the shorter row's permutation. Each shared symbol forbids
        # one distinct (column,symbol) position in the longer permutation.
        total = 0
        for j in range(shared + 1):
            tick()
            term = comb(shared, j) * FACT[a - j]
            total += -term if j % 2 else term
        return FACT[b] * total

    masks, starts, remaining = [], [], []
    for pos, mask in enumerate(state):
        if not masks or mask != masks[-1]:
            masks.append(mask)
            starts.append(pos)
            remaining.append(0)
        remaining[-1] += 1
    eligible = [
        [g for g, mask in enumerate(masks) if mask & (1 << r)]
        for r in range(h)
    ]
    after = list(state)

    def column(r):
        if r < 0:
            return completions(tuple(sorted(filter(None, after))))
        bit = 1 << r
        total = 0
        for g in eligible[r]:
            tick()
            copies = remaining[g]
            if copies:
                pos = starts[g] + copies - 1
                remaining[g] -= 1  # Cannot choose this symbol twice here.
                after[pos] = masks[g] ^ bit
                total += copies * column(r - 1)
                after[pos] = masks[g]
                remaining[g] += 1
        return total

    return column(h - 1)


def lt(p):
    state = tuple((1 << sum(w >= v for w in p)) - 1
                  for v in range(p[0], 0, -1))
    return completions(state)


def verify_domain(lam, mu, i):
    if len(lam) != len(mu) or not 1 <= i < len(lam):
        raise ValueError("invalid row index or row count")
    if any(x != y + int(j == i) for j, (x, y) in enumerate(zip(lam, mu), 1)):
        raise ValueError("not the specified single-cell addition")
    for p in (lam, mu):
        if any(w < 1 for w in p) or any(x < y for x, y in zip(p, p[1:])):
            raise ValueError("not a partition")
        # Independent literal test of every nonempty row subsequence.
        for mask in range(1, 1 << len(p)):
            tick()
            q = [w for r, w in enumerate(p) if mask & (1 << r)]
            for t in range(1, len(q) + 1):
                tick()
                if sum(q[:t]) < sum(min(t, w) for w in q):
                    raise ValueError("failed direct wideness check")


def direct_lt(p):
    # Independent row-permutation counter. Here masks are forbidden SYMBOLS
    # in individual COLUMNS, not outstanding rows of individual symbols.
    @lru_cache(maxsize=65_536)
    def last_permutation(n, blocks):
        tick()
        if not blocks:
            return factorial(n)
        forbidden = blocks[-1]
        rest = blocks[:-1]
        union = forbidden
        for mask in rest:
            union |= mask
        # Assign a symbol to this particular constrained column. Symbols
        # outside the union are all unrestricted in every remaining column.
        free = n - union.bit_count()
        total = free * last_permutation(n - 1, rest) if free else 0
        choices = union & ~forbidden
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            reduced = tuple(sorted(x & ~bit for x in rest if x & ~bit))
            total += last_permutation(n - 1, reduced)
        return total

    @lru_cache(maxsize=8192)
    def rows(j, blocks):
        tick()
        w = p[j]
        if j == 0:
            return last_permutation(w, blocks)
        m = len(blocks)
        placed = [0] * m

        def insert(c, unused):
            tick()
            if c == m:
                # New columns have no cells below. All orders of the
                # unused symbols there give bijective upper completions
                # by permuting those columns, since all upper rows cover them.
                board = placed.copy()
                while unused:
                    tick()
                    bit = unused & -unused
                    unused ^= bit
                    board.append(bit)
                return factorial(w - m) * rows(j - 1, tuple(sorted(board)))
            total = 0
            choices = unused & ~blocks[c]
            while choices:
                tick()
                bit = choices & -choices
                choices ^= bit
                placed[c] = blocks[c] | bit
                total += insert(c + 1, unused ^ bit)
            return total

        return insert(0, (1 << w) - 1)

    try:
        return rows(len(p) - 1, ())
    finally:
        rows.cache_clear()
        last_permutation.cache_clear()


def main():
    global deadline
    status, witness = "none_found", None
    note = "No tested pair violated the inequality."
    count, last = 0, None
    finished = verifying = False
    try:
        for score, lam, mu, i in cases():
            tick()
            a, b = lt(lam), lt(mu)
            if a < b:
                verifying = True
                deadline = START + 890
                verify_domain(lam, mu, i)
                va, vb = direct_lt(lam), direct_lt(mu)
                if (va, vb) != (a, b) or not va < vb:
                    raise ArithmeticError("independent counts did not confirm the result")
                witness = {"lambda": lam, "mu": mu, "i": i,
                           "LT_lambda": va, "LT_mu": vb}
                status = "counterexample"
                note = "Independent row enumeration confirmed the strict decrease."
            count += 1
            last = (score, sum(lam), len(lam), lam[::-1], i)
            if witness is not None:
                break
        else:
            finished = True
    except TimeUp:
        if verifying:
            status = "error"
            note = "Independent verification exceeded the time budget, so no witness is reported."
        else:
            note = "The search reached its wall-time cutoff."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    domain = ("admissible wide pairs with 23 <= |lambda| <= 30 and "
              "2 <= i < ell (1-based), ordered increasingly by "
              "(S, |lambda|, ell, reversed(lambda), i), "
              "S = sum_{r=3}^ell (2*r-5)*lambda_r")
    if finished:
        checked = f"All {count} pairs: {domain}."
    elif last is None:
        checked = f"Empty prefix (0 pairs) of {domain}."
    else:
        checked = f"First {count} pairs of {domain}, through {json.dumps(last)} inclusive."
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
