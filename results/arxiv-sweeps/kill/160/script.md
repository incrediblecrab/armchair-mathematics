```python
import time

DEADLINE = time.monotonic() + 840

import json
from math import gcd


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def cases():
    # No checks were reported for the displayed list. Start at its smallest
    # possible largest generator, and search in increasing order of that cost.
    for cost in range(8, 11):
        tick()
        for a in range(3, (cost - 2) // 2 + 1):
            tick()
            for k in range(2, a):
                tick()
                for h in range(2, (cost - k) // a + 1):
                    tick()
                    d, rem = divmod(cost - a * h, k)
                    if rem == 0 and d > 0 and gcd(a, d) == 1:
                        yield a, k, h, d


def euclidean_entries(x, y):
    entries = set()
    while True:
        tick()
        entries.update((x, y))
        if x == y:
            return entries
        if x > y:
            x -= y
        else:
            y -= x


def proves_unit_delta(a, h, gens):
    if h != 2:
        return False

    # The exceptional generators (those after ah) have distinct nonzero
    # residues modulo a because k<a and gcd(a,d)=1.
    rep = {g % a: g for g in gens[2:]}
    rep[0] = 0
    for i in range(2, len(gens)):
        tick()
        for j in range(i, len(gens)):
            tick()
            total = gens[i] + gens[j]
            z = rep.get(total % a)
            if z is None or z > total:
                return False
            q, r = divmod((total - z) // a, h)
            # Replace the pair by q copies of ah, r copies of a, and z if
            # nonzero. The sum is unchanged; the length must change by <= 1.
            if not 1 <= q + r + int(z != 0) <= 3:
                return False

    # Each replacement reduces the exceptional count. Once at most one
    # remains, split every ah into two a's. The residue fixes the exceptional
    # generator or its absence, and the sum then fixes the number of a's.
    # Thus any two factorizations connect through the same normal form in
    # length steps of at most one. Gap 1 itself occurs at s=ah.
    return True


def verify(a, k, h, d, gap):
    # Independent check from the length-set definition, without rewrites.
    if not (a > 0 and d > 0 and h > 1 and 1 < k < a and gcd(a, d) == 1):
        raise ValueError("the tuple is outside the stated domain")
    if gap <= 1 or gap not in (h - 1, d):
        raise ValueError("the proposed nonunit gap is not in the initial pair")

    coins = [a, a * h]
    for _ in range(k):
        tick()
        coins.append(coins[-1] + d)

    period = 1
    for g in coins:
        tick()
        period = period // gcd(period, g) * g
    tail = max(period, 1 + sum(period - g for g in coins))
    if tail > 2048:
        raise ValueError("the independent verification table exceeds its cap")

    # Bit l of lengths[s] means exactly l summands. In increasing s order,
    # the source row already permits arbitrarily many of the current coin.
    lengths = [0] * tail
    lengths[0] = 1
    for g in coins:
        tick()
        for s in range(g, tail):
            tick()
            lengths[s] |= lengths[s - g] << 1

    # At s>=tail every factorization contains period/g copies of some g:
    # otherwise its sum is at most sum(period-g). Removing such a block,
    # or appending any such block, proves L(s) = L(s-period) + shifts
    # (set addition). Translates of an integer interval with at least
    # min_size entries touch or overlap and cannot decrease its size.
    shifts = sorted(period // g for g in coins)
    min_size = max(y - x for x, y in zip(shifts, shifts[1:]))
    unit_at = None
    for s, bits in enumerate(lengths):
        tick()
        size = 0
        if bits:
            lo = (bits & -bits).bit_length() - 1
            size = bits.bit_length() - lo
            if (bits >> lo) != (1 << size) - 1:
                raise ValueError("a directly computed length set is not an interval")
            if size >= 2 and unit_at is None:
                unit_at = s
        # These last period rows seed induction for every s>=tail.
        if s >= tail - period and size < min_size:
            raise ValueError("the interval induction has an insufficient base row")
    if unit_at is None:
        raise ValueError("no adjacent lengths witnessing gap one were verified")
    return {"period": period, "tail_from": tail, "sum_with_gap_one": unit_at}


def search(decided):
    for a, k, h, d in cases():
        tick()
        # Strict reading: ah is a single summand in the displayed list,
        # even though it is redundant as a semigroup generator.
        gens = [a] + [a * h + j * d for j in range(k + 1)]
        if not proves_unit_delta(a, h, gens):
            continue  # Inconclusive, not counted as a decided tuple.
        expected = euclidean_entries(h - 1, d)
        if expected == {1}:
            decided.append((a, k, h, d))
            continue
        gap = max(expected)  # h=2 here, so a mismatch has max(expected)>1.
        certificate = verify(a, k, h, d, gap)
        decided.append((a, k, h, d))
        witness = {
            "a": a, "k": k, "h": h, "d": d, "generators": gens,
            "E": sorted(expected), "Delta": [1], "missing_from_Delta": gap,
            "interval_certificate": certificate,
        }
        return "counterexample", witness, (
            f"Every nonempty length set is an integer interval, but {gap} "
            "belongs to the initial Euclidean pair."
        )
    return "none_found", None, "No mismatch was certified in the completed cases."


if __name__ == "__main__":
    decided = []
    try:
        status, witness, note = search(decided)
    except TimeoutError:
        status, witness, note = "none_found", None, "The search reached its time limit."
    except ValueError as exc:
        status, witness, note = "error", None, f"Independent verification failed: {exc}."
    print(json.dumps({
        "status": status,
        "checked": f"All s in S for the following fully decided (a,k,h,d) tuples: {decided}",
        "witness": witness,
        "note": note,
    }))
```
