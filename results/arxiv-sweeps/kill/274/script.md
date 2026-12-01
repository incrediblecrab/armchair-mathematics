```python
import time

START = time.monotonic()
SEARCH_END = START + 820
VERIFY_END = START + 890  # Reserve time for an independent recount and final output.

import json
from functools import lru_cache
from math import comb, factorial

LO, HI = 23, 30
FACT = tuple(factorial(i) for i in range(HI + 1))


class TimeLimit(Exception):
    pass


def poll(deadline=SEARCH_END):
    if time.monotonic() >= deadline:
        raise TimeLimit


def first_column_impossible(shape):
    # The i shortest rows need i distinct first-column symbols, all at most r.
    return any(r < i for i, r in enumerate(reversed(shape), 1))


def targets(left, cap, prefix=()):
    """Stream decreasing partitions with at most one part equal to 1."""
    poll()
    if left <= 1:
        yield prefix + ((1,) if left else ())
        return
    for part in range(min(left, cap), 1, -1):
        poll()
        yield from targets(left - part, part, prefix + (part,))


def cases():
    # Strict reading: the size window is for lambda, and there is no wideness
    # restriction. A target uniquely determines k and mu: remove its first
    # column, dropping only the optional final singleton. Thus both k choices
    # are tested whenever their respective targets are in the window.
    for band in range(HI + 1):
        poll()
        for n in range(LO, HI + 1):
            poll()
            for lam in targets(n, n):
                poll()
                mu = tuple(r - 1 for r in lam if r > 1)
                cost = 0
                if len(lam) > 2 and not first_column_impossible(mu):
                    # Number of cells visited before the cheap two-row tail.
                    cost = 2 * lam[2] + sum(lam[2:])
                if cost == band:
                    yield cost, mu, len(lam), lam


@lru_cache(maxsize=1024)
def lt(shape):
    """Backtrack on row-permutation prefixes, advancing one column at a time."""
    poll()
    if not shape:
        return 1
    if first_column_impossible(shape):
        return 0

    rows = shape[::-1]  # Traversal order only; equal-length rows remain distinct.
    bits = tuple(1 << i for i in range(len(rows)))

    # A symbol's mask says exactly which rows still need it. Symbols with
    # identical masks have interchangeable futures, but are counted as labeled.
    initial = {}
    for symbol in range(1, rows[-1] + 1):
        poll()
        mask = sum(bit for r, bit in zip(rows, bits) if symbol <= r)
        initial[mask] = initial.get(mask, 0) + 1

    @lru_cache(maxsize=8192)
    def column(c, profile):
        poll()
        live = tuple(i for i, r in enumerate(rows) if r > c)
        if not live:
            return 1
        a = rows[-1] - c
        if len(live) == 1:
            return FACT[a]

        pool = dict(profile)
        if len(live) == 2:
            b = rows[-2] - c
            shared = pool.get(bits[live[0]] | bits[live[1]], 0)
            # Fix any of the b! shorter-row permutations. Each shared symbol
            # forbids one distinct position in the longer row.
            total = 0
            for t in range(shared + 1):
                poll()
                term = comb(shared, t) * FACT[a - t]
                total += -term if t % 2 else term
            return FACT[b] * total

        choices = tuple(tuple(m for m in pool if m & bits[i]) for i in live)
        due = [[] for _ in live]
        for m in pool:
            poll()
            needed = 0
            tight = False
            for j, i in enumerate(live):
                if m & bits[i]:
                    needed += 1
                    slots = rows[i] - c
                    # This symbol needs distinct columns for these rows, all
                    # within the next 'slots' columns. Equality forces its use
                    # in this column by one of the first j+1 live rows.
                    if needed > slots:
                        return 0
                    if needed == slots and not tight:
                        due[j].append(m)
                        tight = True

        used = []

        def place(j):
            poll()
            if j and due[j - 1] and any(pool[m] for m in due[j - 1]):
                return 0
            if j == len(live):
                after = pool.copy()
                for m in used:
                    if m:
                        after[m] = after.get(m, 0) + 1
                key = tuple(sorted((m, qty) for m, qty in after.items() if qty))
                return column(c + 1, key)

            total = 0
            bit = bits[live[j]]
            for m in choices[j]:
                poll()
                qty = pool[m]
                if qty:
                    # Do not return this symbol to the pool until the column
                    # is finished. This includes the optional singleton's pick.
                    pool[m] = qty - 1
                    used.append(m ^ bit)
                    total += qty * place(j + 1)
                    used.pop()
                    pool[m] = qty
            return total

        return place(0)

    try:
        return column(0, tuple(sorted(initial.items())))
    finally:
        column.cache_clear()


def direct_lt(shape):
    """Independent row-major recount using actual symbol bits in each column."""
    rows = shape[::-1]
    occupied = [0] * max(rows, default=0)

    def row(i):
        poll(VERIFY_END)
        if i == len(rows):
            return 1
        width = rows[i]
        old = rows[i - 1] if i else 0
        last = i + 1 == len(rows)

        def fill(c, unused):
            poll(VERIFY_END)
            if c == old:
                # Earlier rows have no cells here; every later row contains
                # all these columns. Permuting this free suffix bijects its
                # completions, so count one explicit ordering with its weight.
                if last:
                    return FACT[width - c]
                rest = unused
                for j in range(c, width):
                    poll(VERIFY_END)
                    bit = rest & -rest
                    occupied[j] = bit
                    rest ^= bit
                count = row(i + 1)
                for j in range(c, width):
                    poll(VERIFY_END)
                    occupied[j] = 0
                return FACT[width - c] * count

            legal = unused & ~occupied[c]
            total = 0
            while legal:
                poll(VERIFY_END)
                bit = legal & -legal
                legal ^= bit
                occupied[c] |= bit
                total += extend(c + 1, unused ^ bit)
                occupied[c] ^= bit
            return total

        # Only on the last row: earlier choices in this row cannot affect
        # any later column except through the set of unused symbols.
        extend = lru_cache(maxsize=4096)(fill) if last else fill
        try:
            return extend(0, (1 << width) - 1)
        finally:
            if last:
                extend.cache_clear()

    return row(0)


def verify(mu, k, lam, small, large):
    poll(VERIFY_END)
    if any(x < 1 for x in mu) or any(x < y for x, y in zip(mu, mu[1:])):
        raise ValueError("the candidate source is not a partition")
    if k not in (len(mu), len(mu) + 1):
        raise ValueError("the candidate column height is outside the domain")
    padded = mu + (0,) * (k - len(mu))
    if tuple(x + 1 for x in padded) != lam or not LO <= sum(lam) <= HI:
        raise ValueError("the candidate target failed reconstruction")
    u = direct_lt(mu)
    v = direct_lt(lam)
    if (u, v) != (small, large) or not v < u:
        raise ArithmeticError("the independent counts did not confirm the candidate")
    return {"mu": mu, "k": k, "lambda": lam, "LT_mu": u, "LT_lambda": v}


def search():
    done = 0
    last = None
    exhausted = verifying = False
    witness = None
    status = "none_found"
    note = "The size window was exhausted without a strict decrease."

    try:
        for cost, mu, k, lam in cases():
            poll()
            small = lt(mu)
            if small:  # Zero cannot exceed a filling count.
                large = lt(lam)
                if large < small:
                    verifying = True
                    witness = verify(mu, k, lam, small, large)
            done += 1
            last = (cost, lam)
            if witness is not None:
                status = "counterexample"
                note = "Independent row-by-row counting confirmed the strict decrease."
                break
        else:
            exhausted = True
    except TimeLimit:
        if verifying:
            status = "error"
            note = "The time limit interrupted independent verification of a candidate."
        else:
            note = "The search deadline was reached without a strict decrease in the completed pairs."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    window = f"admissible (mu,k) with {LO} <= sum(lambda) <= {HI}"
    if exhausted:
        checked = f"All {done} {window}."
    elif last is None:
        checked = f"No completed pairs among {window}."
    else:
        cost, lam = last
        checked = (
            f"The first {done} {window}, through cost={cost}, lambda={list(lam)} "
            "inclusive, ordered by increasing cost, increasing sum(lambda), then "
            "decreasing lexicographic lambda. Cost is zero if lambda has at most "
            "two rows or the i-th shortest mu row has length < i for some i "
            "(one-based); otherwise it is twice the third largest lambda part "
            "plus the sum of all lambda parts from the third onward."
        )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
