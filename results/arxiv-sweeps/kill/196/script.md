```python
import time

START = time.monotonic()
DEADLINE = START + 800  # Reserve time for independent verification.

import json
from fractions import Fraction
from functools import lru_cache


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


# Strict reading: the hard budget applies to every realizable history, even
# repeated queries and histories of negligible probability. A determined bit
# can be predicted correctly. Repeats therefore do not change the dimension.
# For the mean, deleting determined points leaves a uniform relative order on
# the others. Their interleaving reveals nothing about the target; using it to
# choose between feasible strategies cannot beat the better strategy.


def lg(n):
    return n.bit_length() - 1


def certify_large_case():
    # A cheap exact test beyond 10^5, at a size where natural itself fails.
    # After the first 1, the two endpoints range independently over chains.
    # A chain of n endpoint choices has dimension floor(log2(n)): balanced
    # threshold queries give the lower bound, and majority halves the number
    # of choices on each mistake. For two chains the dimensions add: concatenate
    # the two adversarial trees for the lower bound, use majority for the upper.
    h = 1 << 16
    m = 2 * h - 1
    n = 1 + m * (m + 1) // 2
    d = 2 * lg(h)
    # The positive branch at h has h choices per endpoint; log2(n) bounds
    # dimension from above by counting distinct leaves.
    if lg(n) != d:
        raise ArithmeticError("large-case dimension bounds did not meet")

    # Change natural only on the very first query, predicting 1 if it is h.
    # Off-center first positive: at most one endpoint has >= h choices.
    # This also holds for a delayed first positive after any initial negative.
    # After a negative at h, each remaining run has at most h-1 points.
    worst_bound = max(d, 1 + lg(h - 1) + lg(m), 2 + 2 * lg(h - 1))
    # Only the first prediction can differ. At h, exactly h^2 targets say 1.
    if worst_bound > d or n - 2 * h * h > 0:
        raise ArithmeticError("large-case learner certificate failed")
    return m


# Before a positive, the consistent targets are the empty interval and every
# interval inside one surviving run. Runs are exchangeable under relabelling.
# After a positive, majority is both Bayes-optimal and dimension-optimal on
# the two endpoint chains. Predictions cannot affect the future observations.
MAX_M = 80
FACT = [1]


def splits(g):
    """Stream (point multiplicity, negative runs, left/right endpoint counts)."""
    for i, length in enumerate(g):
        tick()
        if i and g[i - 1] == length:
            continue
        copies = g.count(length)
        rest = g[:i] + g[i + 1:]
        for a in range((length + 1) // 2):
            tick()
            c = length - 1 - a
            neg = rest + ((a,) if a else ()) + ((c,) if c else ())
            yield copies * (1 if a == c else 2), tuple(sorted(neg)), a + 1, c + 1


@lru_cache(maxsize=65536)
def dimension(g):
    tick()
    best = 0
    for _, neg, left, right in splits(g):
        tick()
        d0 = dimension(neg)
        d1 = lg(left) + lg(right)
        # Complete-tree recursion: equal child dimensions gain one level;
        # otherwise the learner can predict toward the larger child.
        best = max(best, max(d0, d1) + int(d0 == d1))
    return best


@lru_cache(maxsize=MAX_M + 1)
def chain_total(n):
    """Majority loss summed over n endpoints and (n-1)! threshold orders."""
    tick()
    if n == 1:
        return 0
    w = FACT[n - 2]
    total = 0
    for i in range(1, n):
        tick()
        j = n - i
        total += (min(i, j) * w
                  + (w // FACT[i - 1]) * chain_total(i)
                  + (w // FACT[j - 1]) * chain_total(j))
    return total


@lru_cache(maxsize=65536)
def loss(g, b):
    """Total loss over targets and orders; None denotes the fixed natural rule."""
    tick()
    if not g:
        return 0
    r = sum(g)
    n = 1 + sum(s * (s + 1) // 2 for s in g)
    w = FACT[r - 1]
    total = 0
    for mult, neg, left, right in splits(g):
        tick()
        pos = left * right
        # Each endpoint's relative query order is uniform. Both divisions
        # are exact: pos contains its chain size, w its query factorial.
        post = ((pos * w // FACT[left]) * chain_total(left)
                + (pos * w // FACT[right]) * chain_total(right))

        # In budgeted calls b >= dimension(g), so the correctly predicted
        # branch is always feasible. Check the mistaken branch separately.
        best = None
        if b is None or lg(left) + lg(right) < b:
            best = pos * w + loss(neg, b)
        if b is not None and dimension(neg) < b:
            other = (n - pos) * w + loss(neg, b - 1)
            if best is None or other < best:
                best = other
        if best is None:
            raise ArithmeticError("dimension and feasible predictions disagree")
        total += mult * (post + best)
    return total


def verify(m, d):
    # Independent truth-table solver. No run split formulas, endpoint value
    # formulas, dimension oracle, or primary memo entries are used here.
    initial = [0]
    for lo in range(m):
        tick()
        row = 0
        for hi in range(lo, m):
            tick()
            row |= 1 << hi
            initial.append(row)
    root = tuple(sorted(initial))
    cap = min(49152, 4_000_000 // len(root))

    def pack(rows, before_positive):
        # Drop only constant columns, then relabel the rest bijectively.
        # Sorting disconnected blocks improves reuse; it is not needed for
        # correctness. Every target remains a separate, equally weighted row.
        tick()
        if len(rows) == 1:
            return (0,)
        union = links = 0
        common = rows[0]
        for x in rows:
            tick()
            union |= x
            common &= x
            if before_positive:
                links |= x & (x >> 1)
        varying = union ^ common
        end = varying.bit_length()
        blocks = []
        i = 0
        while i < end:
            tick()
            if not ((varying >> i) & 1):
                i += 1
                continue
            start = i
            i += 1
            while (i < end and ((varying >> i) & 1)
                   and (not before_positive or ((links >> (i - 1)) & 1))):
                tick()
                i += 1
            blocks.append((i - start, start))
        if before_positive:
            blocks.sort()
        moves = []
        offset = 0
        for width, start in blocks:
            tick()
            moves.append((start, (1 << width) - 1, offset))
            offset += width
        packed = []
        for x in rows:
            tick()
            y = 0
            for start, mask, offset in moves:
                tick()
                y |= ((x >> start) & mask) << offset
            packed.append(y)
        return tuple(sorted(packed))

    @lru_cache(maxsize=cap)
    def children(rows, pre, q):
        tick()
        zero, one = [], []
        bit = 1 << q
        for x in rows:
            tick()
            (one if x & bit else zero).append(x)
        if not zero or not one:
            raise ArithmeticError("verification retained a constant column")
        return pack(zero, pre), pack(one, False)

    @lru_cache(maxsize=cap)
    def value(rows, pre, b):
        # Sum over targets of expected future loss. None as a return value
        # means infeasible; None as the input budget selects natural instead.
        tick()
        if b is not None and b < 0:
            return None
        if len(rows) == 1:
            return 0
        if b == 0:
            return None  # An informative point has both realizable answers.
        k = rows[-1].bit_length()
        total = 0
        for q in range(k):
            tick()
            pair = children(rows, pre, q)
            preds = ((int(not pre and len(pair[1]) > len(pair[0])),)
                     if b is None else (0, 1))
            best = None
            for pred in preds:
                cost = len(pair[1 - pred])
                for answer, child in enumerate(pair):
                    sub = value(child, pre and answer == 0,
                                None if b is None else b - int(answer != pred))
                    if sub is None:
                        break
                    cost += sub
                else:
                    if best is None or cost < best:
                        best = cost
            if best is None:
                return None  # The adversary can choose this q.
            total += best
        return Fraction(total, k)

    try:
        # Feasibility at d and infeasibility at d-1 verify minimality directly.
        if value(root, True, d - 1) is not None:
            raise ArithmeticError("a smaller worst-case budget was feasible")
        opt = value(root, True, d)
        nat = value(root, True, None)
        if opt is None or nat is None:
            raise ArithmeticError("verification found an infeasible root")
        return Fraction(opt, len(root)), Fraction(nat, len(root))
    finally:
        value.cache_clear()
        children.cache_clear()


def main():
    global DEADLINE
    last = -1
    large = pending = witness = None
    status = "none_found"
    note = "No completed size refuted the conjecture."
    try:
        # Constant-time certificate first, then unrestricted optimizations in
        # increasing size. The reported small-size natural tests did not
        # optimize over all eligible learners.
        large = certify_large_case()
        for m in range(MAX_M + 1):
            tick()
            if m:
                FACT.append(FACT[-1] * m)
            g = (m,) if m else ()
            d = dimension(g)
            opt, nat = loss(g, d), loss(g, None)
            if opt > nat:
                pending = m
                DEADLINE = START + 870
                vopt, vnat = verify(m, d)
                denominator = (1 + m * (m + 1) // 2) * FACT[m]
                if (vopt <= vnat or vopt != Fraction(opt, denominator)
                        or vnat != Fraction(nat, denominator)):
                    raise ArithmeticError("independent exact means disagreed")
                witness = {"m": m, "D_m": d, "constrained_mean": str(vopt),
                           "natural_mean": str(vnat)}
                last = m
                status = "counterexample"
                note = "The independently verified minimum at the optimal hard budget exceeds the natural mean."
                break
            last = m
    except TimeLimit:
        if pending is None:
            note = "The search reached its time cutoff without a verified counterexample."
        else:
            status = "error"
            note = f"Independent verification at m={pending} did not finish before its cutoff."
    except (ArithmeticError, ValueError, RuntimeError, MemoryError) as exc:
        status = "error"
        witness = None
        note = f"Computation stopped with {type(exc).__name__}: {exc}."

    checked = []
    if last >= 0:
        checked.append(f"every integer 0 <= m <= {last} (exact constrained and natural means)")
    if large is not None:
        checked.append(f"m = {large} (explicit qualifying learner certified)")
    print(json.dumps({"status": status, "checked": "; ".join(checked) or "no completed sizes",
                      "witness": witness, "note": note}, allow_nan=False))


if __name__ == "__main__":
    main()
```
