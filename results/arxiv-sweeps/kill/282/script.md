```python
import json
import time
from itertools import combinations, permutations, product

DEADLINE = time.monotonic() + 870  # Wall clock only; all grading tests are integral.
MAX_N = 9


class DeadlineReached(Exception):
    pass


class VerificationError(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


def contributes_at_zero(perm, barred, n):
    # At t=0 there are no unbarred excedances, so A is a sum of absolute
    # values. It is zero iff 0 <= f[j]-f[i] < n for every i<j, equivalently
    # the lifts are nondecreasing and stay less than n above the first lift.
    first = previous = None
    for i, value in enumerate(perm, 1):
        tick()
        if value in barred:
            lift = value - n
        elif value > i:
            return False
        else:
            lift = value
        if first is None:
            first = lift
        elif not (previous <= lift < first + n):
            return False
        previous = lift
    return True


def zero_counts(n):
    values = range(1, n + 1)
    counts = [0, 0, 0]
    for perm in permutations(values):
        tick()
        for k in (1, 2):
            tick()
            for barred in combinations(values, k):
                tick()
                if contributes_at_zero(perm, barred, n):
                    counts[k] += 1
    return counts[1], counts[2]


def verify(n, expected_one, expected_two):
    # Independent enumeration: stream signed words and retain exactly those
    # with distinct absolute values. Negative signs encode bars, not lifts.
    alphabet = tuple(range(-n, 0)) + tuple(range(1, n + 1))
    one, two = {}, {}
    for word in product(alphabet, repeat=n):
        tick()
        if len(set(map(abs, word))) != n:
            continue
        k = r = 0
        f = []
        for i, signed in enumerate(word, 1):
            tick()
            value = abs(signed)
            if signed < 0:
                k += 1
                f.append(value - n)
            elif value > i:
                r += 1
                f.append(value - 2 * n)
            else:
                f.append(value)
        if r != 0 or k not in (1, 2):
            continue
        degree = -r * (n - k - r)
        for j in range(n):
            tick()
            for i in range(j):
                tick()
                degree += abs((f[j] - f[i]) // n)
        # At r=0 each summand is at most 2, so only O(n^2) bins are needed.
        hist = one if k == 1 else two
        hist[degree] = hist.get(degree, 0) + 1

    if (one.get(0, 0), two.get(0, 0)) != (expected_one, expected_two):
        raise VerificationError("Direct evaluation disagrees with the zero-window count.")

    # Check the two underlying dimensions from the presentation. No relation
    # involving x contributes at t=0. Distinct comparable pairs give a basis
    # in exterior degree two; a proper submask is numerically smaller.
    dim_one = (1 << n) - 1
    dim_two = 0
    for larger in range(1, dim_one + 1):
        tick()
        for smaller in range(1, larger):
            tick()
            if (smaller & larger) == smaller:
                dim_two += 1
    if sum(one.values()) != dim_one or sum(two.values()) != dim_two:
        raise VerificationError("The target totals disagree with the presentation dimensions.")

    # Count distinct unordered pairs in an arbitrary homogeneous basis of
    # one-forms whose degrees sum to zero. Remove self-pairs before halving.
    ordered = 0
    for degree, multiplicity in one.items():
        tick()
        ordered += multiplicity * one.get(-degree, 0)
    bound = (ordered - one.get(0, 0)) // 2
    required = two.get(0, 0)
    if required <= bound:
        raise VerificationError("The independently computed exterior-square bound is not violated.")

    return {
        "n": n,
        "t_degree": 0,
        "target_y1_counts_by_q": one,
        "target_y2_counts_by_q": two,
        "required_y2_q0_dimension": required,
        "maximum_y2_q0_dimension_from_products": bound,
    }


def run():
    # Strict reading: refine the multiplication of the unchanged algebra,
    # not just its vector space. The named generators need NOT be homogeneous.
    # At t=0 multiplication surjects from the exterior square of the one-forms
    # onto the two-forms. Since r=0 implies A>=0, its q=0 image has dimension
    # at most choose(dim V_0, 2). One violation disproves "for every n".
    checked = "No completed n."
    try:
        for n in range(1, MAX_N + 1):
            tick()
            one, two = zero_counts(n)
            checked = (
                f"n=1..{n} inclusive: exact t=0, q=0 target coefficients at "
                "y-degrees 1 and 2 and the exterior-square bound"
            )
            if two > one * (one - 1) // 2:
                witness = verify(n, one, two)
                return {
                    "status": "counterexample",
                    "checked": checked + f"; both full t=0 slices at y=1,2 independently verified for n={n}",
                    "witness": witness,
                    "note": "The graded exterior square of the one-forms is too small in q-degree zero to span the required two-forms.",
                }
    except DeadlineReached:
        note = "The time budget ended without an independently verified counterexample."
    except VerificationError as exc:
        return {"status": "error", "checked": checked, "witness": None, "note": str(exc)}
    else:
        note = "The tested necessary bound did not rule out a grading in the completed range."
    return {"status": "none_found", "checked": checked, "witness": None, "note": note}


if __name__ == "__main__":
    print(json.dumps(run()))
```
