import json
from math import factorial, lcm


def every_multiset_hits(total, cap, low, high):
    """Every partition of total with parts <= cap has a subset sum in [low, high]."""
    h = lcm(*range(1, cap + 1))
    # Bundle equal parts i into packets of mass h. The leftover mass
    # of denomination i is at most h-i. Enough packets give high exactly.
    loss = sum(h - i for i in range(1, cap + 1))
    if high % h == 0 and total - loss >= high:
        return True

    # Only needed for the 31-vertex instance. Bits are attainable sums;
    # nonincreasing part order covers each multiset exactly once.
    window = (1 << (high + 1)) - (1 << max(0, low))

    def visit(left, largest, bits):
        if bits & window:
            return True
        if left == 0:
            return False
        return all(visit(left - i, i, bits | (bits << i))
                   for i in range(1, min(largest, left) + 1))

    return visit(total, cap, 1)


def certify_cpet(a, b):
    """Arm lengths are a, b, 2, 1. Reserve a largest part L for the hub."""
    n = a + b + 4
    d = a - b
    assert n % 2 == 1 and n % 3 != 0

    # If L>=4, keep both short arms in the hub block. Of the remaining
    # R=n-L vertices, put whole parts of total s on the b-arm and the
    # rest on the a-arm, cutting consecutively from the tips. They fit iff
    # s lies in I=[b+4-L,b]. Its complement sum works just as well, so
    # it suffices to hit I or J=[a+4-L,a].
    first = d + 3
    assert a + 4 - first <= b + 1 and d >= 3
    # For every L>=first, I and J therefore cover [b+4-L,a], at least L
    # consecutive integers. Prefix sums start at 0, end at R>=b+4-L,
    # and jump by at most L: one hits the interval (possibly 0 itself).

    # L=1 is trivial. For L=2, odd n guarantees a 1. Detach the short
    # arms as parts 1 and 2; the remaining tree is a path.
    for largest in range(3, first):
        # If L=3, not all parts are 3. Detach a part r=1 or 2 as the
        # corresponding whole short arm. The hub now needs only 4-r
        # vertices before extending into the long arms.
        for r in ((1, 2) if largest == 3 else (0,)):
            total = n - largest - r
            low = b + 4 - r - largest
            assert every_multiset_hits(total, largest, low, b)


def coefficient(legs):
    # Theorem 4.1: j cuts with one odd block of size o>=3 and all others
    # even have weight (-1)^k (-2)^j o. Mark a root in the odd block to
    # count o. Eligible cuts are exactly the edges with an even subtree
    # away from the root; any subset of these edges is allowed.
    k = (sum(legs) - 2) // 2
    m = sum(length // 2 for length in legs)
    assert m == k and sum(length % 2 for length in legs) == 2

    # Including odd singletons temporarily, a root with m eligible edges
    # contributes (-1)^k (1-2)^m. This is +1 at the hub and flips across
    # each edge, since its two sides have opposite parity.
    value = 1
    for length in legs:
        value -= length % 2  # sum of alternating signs along this arm

        # A singleton root requires all incident branches even and all
        # incident edges cut. Forcing those cuts multiplies its signed
        # contribution by 2^degree. The hub is ineligible; on an arm the
        # eligible depths have the parity of its length, including the tip.
        sign = 1 if length % 2 == 0 else -1
        value -= sign * (2 + 4 * ((length - 1) // 2))
    return value


def instance(t):
    d = 6 * t + 3
    m = d + 2
    b = factorial(m) // 10
    a = b + d
    # For m>=11, lcm(1,...,m) divides the product of the upper half
    # of 1,...,m. The lower half contributes floor(m/2)!/10 >= m,
    # so the packet certificate suffices without enumerating partitions.
    legs = (a, b, 2, 1)
    certify_cpet(a, b)
    return legs, coefficient(legs)


assert instance(0) == ((15, 12, 2, 1), 7)
t = 1
legs, value = instance(t)
print(json.dumps({
    "violates": value >= 0 and legs.count(1) < 2,
    "parameters": f"t={t}, n={1 + sum(legs)}",
    "value": str(value),
    "construction": (
        f"Take four disjoint paths of edge lengths {legs}. Identify one "
        "endpoint of each into a single hub; make no other identifications "
        "and add no edges."
    ),
}))
