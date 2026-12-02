import json
from math import factorial, gcd


def window_avoidable(n, lo, hi):
    """Can every partition of n with parts >= 3 be ordered so that
    none of its partial sums lies in [lo, hi]?
    """
    assert 0 < lo <= hi and hi - lo < 3 and 2 * hi < n

    # An ordering hits the window at most once. An adjacent swap changes
    # only one partial sum. Thus if every ordering hits, the hit index j
    # never changes under swaps: EVERY j-part sum lies in the window.
    #
    # For fixed length k, balancing the parts (move 1 from a largest to
    # a smallest when they differ by >= 2) can only raise the smallest
    # j-part sum and lower the largest. So a bad partition exists iff
    # a balanced partition is bad for some k,j.
    #
    # The mean j-part sum is j*n/k <= hi < n/2, hence k = 2*j+h, h>0.
    # In sorted order the first and last j parts each sum to >= lo.
    # The h middle parts total <= cap. For any middle part m, j*m
    # lies between the two extreme sums, hence also in the window.
    cap = n - 2 * lo
    for m in range(3, cap + 1):
        for j in range((lo + m - 1) // m, hi // m + 1):
            for h in range(1, cap // 3 + 1):
                k = 2 * j + h
                q, r = divmod(n, k)  # k-r copies of q, r copies of q+1
                if q < 3:
                    continue
                smallest = j * q + max(0, r - (k - j))
                largest = j * q + min(r, j)
                if lo <= smallest and largest <= hi:
                    return False
    return True


def certify_cpet(a, b):
    n = a + b + 4

    # If there is a 2 or there are two 1s, use the whole length-2 leg
    # for those parts. What remains is the spider (a,b,1). If another
    # 1 is needed, remove its short leaf, leaving a path. Otherwise
    # regard the hub and short leaf as a weight-2 unit between b and a:
    # the only forbidden partial sum is b+1.
    #
    # By the adjacent-swap argument, failure would make all j-part sums
    # equal b+1 for some 0<j<k. Exchanging one part shows all parts are
    # equal, of size q>=2 dividing both b+1 and n-2.
    if gcd(b + 1, n - 2) != 1:
        raise ArithmeticError("The length-2 leg reduction is not certified")

    # Exactly one 1 and no 2: take the length-1 leg as the singleton.
    # The hub and length-2 leg now form a weight-3 unit. With no 1 or 2
    # at all, the hub and both short legs instead form a weight-4 unit.
    # In either case, order the blocks along b vertices, the unit, then
    # a vertices. Avoiding cuts inside the unit gives connected blocks.
    for total, width in ((n - 1, 3), (n, 4)):
        if not window_avoidable(total, b + 1, b + width - 1):
            raise ArithmeticError(f"Uncovered partition at core width {width}")


def coefficient(legs):
    # Theorem 4.1: a cut with one odd component C of size >=3 and
    # s even components contributes (-1)^k * (-2)^s * |C|.
    # Count |C| by marking a vertex v in C. Root at v. The admissible
    # cut edges are any subset of the M edges with even-sized away side:
    # nested even subtrees subtract even sizes. Temporarily allowing
    # |C|=1, the signed sum for v is (-1)^(k+M).
    #
    # To subtract |C|=1, all incident edges must be admissible and cut.
    # Forcing those cuts multiplies that signed sum by 2^deg(v).
    n = 1 + sum(legs)
    k = (n - 3) // 2
    assert sum(length % 2 for length in legs) == 2
    assert sum(length // 2 for length in legs) == k

    # At the hub M=k, so its sign is +1. Moving the root across one
    # edge flips its sign since n is odd. The hub cannot be a singleton
    # odd component, because two of its incident branches are odd.
    signed_vertices = 1 - sum(length % 2 for length in legs)
    singleton_correction = 0
    for length in legs:
        # Eligible vertices have an even tail beyond them: the leaf
        # (weight 2) and every second interior vertex back from it
        # (weight 4). All have the same sign as the leaf.
        sign = -1 if length % 2 else 1
        singleton_correction += sign * (2 + 4 * ((length - 1) // 2))
    return signed_vertices - singleton_correction


def witness(t):
    d = 6 * t + 3
    b = factorial(d + 1) // 2
    a = b + d
    legs = (a, b, 2, 1)
    n = 1 + sum(legs)
    certify_cpet(a, b)
    value = coefficient(legs)
    return {
        "violates": n % 2 == 1 and value >= 0 and legs.count(1) == 1,
        "parameters": f"t={t}, d={d}, b={b}, n={n}",
        "value": str(value),
        "construction": (
            f"From one hub attach four otherwise disjoint paths of "
            f"{a}, {b}, 2, and 1 edges, respectively. No other vertices or edges."
        ),
    }


if __name__ == "__main__":
    small = witness(0)
    assert small["violates"] and small["value"] == "7"
    print(json.dumps(witness(1)))
