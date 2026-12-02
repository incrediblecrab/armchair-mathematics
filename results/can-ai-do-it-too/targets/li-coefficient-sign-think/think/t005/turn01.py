import json
from functools import lru_cache


def cpet_counts(a, b):
    n = a + b + 4
    cap = (1 << (b + 1)) - 1

    # A largest part s can be the center block: if it was on an arm,
    # replace it there by the old (smaller) center size. Any assignment
    # fitting the arms is realizable by laying blocks from each tip inward.
    @lru_cache(None)
    def count(s, left, limit, used, sums):
        if left == 0:
            # used = load on arms 2 and 1; bit j = attainable load j on
            # arm b. All remaining off-center vertices must fit on arm a.
            best = sums.bit_length() - 1
            return int(used + best >= n - s - a), 1

        covered = total = 0
        for d in range(1, min(left, limit) + 1):
            # Parts arrive in nonincreasing order. Reserve arm 2 for the
            # first two: anything it displaces fits in that two's old slot.
            # Then put as many ones as possible in the free short-arm slots.
            if (d == 2 and used == 0) or (d == 1 and used < 3):
                u, bits = used + d, sums
            else:
                u, bits = used, (sums | (sums << d)) & cap
            good, all_types = count(s, left - d, d, u, bits)
            covered += good
            total += all_types
        return covered, total

    counts = [count(s, n - s, s, 0, 1) for s in range(1, n + 1)]
    return tuple(map(sum, zip(*counts)))


def coefficient(legs):
    # Use three colors with weights (1+h, -1+h, -2h), modulo h^2.
    # Then e1=0, e2=-1, e3=2h, and every higher elementary function is
    # zero. By homogeneity, [h]X is exactly 2*(-1)^k [e_(3,2^k)]X.
    weights = ((1, 1), (-1, 1), (0, -2))

    def attach(parent, child):
        # Entries are (constant, linear term), conditional on root color.
        # The child can have any color other than its parent's.
        c0 = sum(x for x, y in child)
        c1 = sum(y for x, y in child)
        return tuple(
            (p * (c0 - x), q * (c0 - x) + p * (c1 - y))
            for (p, q), (x, y) in zip(parent, child)
        )

    root = weights
    for length in legs:
        arm = weights
        for _ in range(1, length):
            arm = attach(weights, arm)
        root = attach(root, arm)

    k = (1 + sum(legs) - 3) // 2
    value, remainder = divmod(sum(y for x, y in root), 2 * (-1) ** k)
    assert remainder == 0
    return value


# At a=b+3, n=2b+7. If b=1 mod 3, all threes miss; if b=2 mod 3,
# threes and a single two miss (even with that two on the short arm).
# With fours and one three, both long arms must fill exactly, so the
# even arm b cannot use the three and must be divisible by four.
t = 1
b = 12 * t
a = b + 3
legs = (a, b, 2, 1)
n = 1 + sum(legs)
covered, total = cpet_counts(a, b)
c = coefficient(legs)
leaf_neighbors = legs.count(1)

print(json.dumps({
    "violates": covered == total and n % 2 == 1 and c >= 0 and leaf_neighbors < 2,
    "parameters": f"t={t}; n={n}",
    "value": f"coefficient={c}; CPET types={covered}/{total}; "
             f"leaf neighbors of unique degree-4 vertex={leaf_neighbors}",
    "construction": f"From one center grow four otherwise disjoint paths "
                    f"of edge lengths {legs}, with no other edges."
}))
