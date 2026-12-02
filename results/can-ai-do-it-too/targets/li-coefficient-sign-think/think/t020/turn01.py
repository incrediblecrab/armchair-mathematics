import json
from math import gcd


def certify_cpet(b, long_arm, bundle):
    n = b + long_arm + 4
    mid = (n + 1) // 2

    # In a linear layout, keep the hub and both short arms together
    # as a four-vertex core, with the two long arms in path order.
    # The core occupies [b+1,b+4], or [long_arm+1,long_arm+4] on reversal.
    if n % 2 != 1 or not b + 4 <= mid <= long_arm + 1:
        raise ArithmeticError("Median is not between the two core positions")

    # A largest part can contain mid: insert it just before the first
    # remaining part whose prefix sum reaches mid, or append it if none.
    # If it covers neither entire core position, it lies in
    # [b+2,long_arm+3]. Thus every larger size works in one layout:
    # the core block is connected, and all other blocks are path intervals.
    limit = (long_arm + 3) - (b + 2) + 1

    # It remains to handle largest size s <= limit.
    # s=1: all singletons. s=2: odd n forces a 1; put a 1 and a 2
    # on the matching short arms, leaving a path.
    # s=3: since 3 does not divide n, put a smaller part j=1 or 2 on
    # its matching arm. The remaining core has size 4-j <= 3.
    # s>=4: leave the core intact. In both of these last cases reserve
    # s for the core, extending onto the long_arm side if needed.
    if n % 3 == 0 or limit < 5:
        raise ArithmeticError("Small-part reservation is not certified")

    # Reserved mass is at most max(3+2, limit) = limit. Among remaining
    # parts of size j, make bundles of bundle//j equal parts. At most
    # bundle-j mass of that size stays unbundled. Enough full bundles
    # tile the b-arm exactly; unused parts tile the remaining path.
    if b % bundle or any(bundle % j for j in range(1, limit + 1)):
        raise ArithmeticError("Bundle divisibility failed")
    unbundled_bound = sum(bundle - j for j in range(1, limit + 1))
    if n - limit - unbundled_bound < b:
        raise ArithmeticError("Not enough guaranteed bundle mass")


def sign(k):
    return -1 if k % 2 else 1


def coefficient(arms):
    # Specialize the color variables to (1, -1-z, z, 0, ...).
    # Then e1=0, e2=-1+O(z), e3=-z+O(z^2), and higher e's vanish.
    # In odd degree n=3+2k, only e3*e2^k contributes to [z].
    n = 1 + sum(arms)
    k = (n - 3) // 2
    a = 1 + sum(s // 2 for s in arms)  # Even distance from hub
    b = n - a

    # Colorings not using z give (-1-z)^a + (-1-z)^b.
    linear = a * sign(a) + b * sign(b)

    # If only v uses z, the two colorings of any odd component of T-v
    # cancel. If all components are even, the contribution is 2^deg(v)
    # times (-1)^(number of odd-distance vertices other than v).
    # The hub cannot contribute here because it has odd arms.
    assert n % 2 == 1 and any(s % 2 for s in arms)
    for s in arms:
        # Distal size must be even, so eligible distances have parity s.
        # One eligible vertex is a leaf; all the others have degree two.
        weight = 2 + 4 * ((s + 1) // 2 - 1)
        linear += sign(b - s % 2) * weight

    return sign(k + 1) * linear


def solve(t):
    d = 6 * t + 3
    limit = d + 2
    bundle = 1
    for j in range(1, limit + 1):
        bundle = bundle // gcd(bundle, j) * j

    b = limit * bundle
    arms = (1, 2, b, b + d)
    n = 1 + sum(arms)
    certify_cpet(b, b + d, bundle)
    c = coefficient(arms)
    leaves_at_hub = arms.count(1)

    return {
        "violates": len(arms) == 4 and leaves_at_hub < 2 and c >= 0,
        "parameters": f"t={t}, d={d}, b={b}, n={n}, bundle={bundle}",
        "value": (f"missing types=0; leaf neighbors of sole degree-4 vertex="
                  f"{leaves_at_hub}; [e_(3,2^{(n-3)//2})]X_T={c}"),
        "construction": (f"Join one endpoint of each of four disjoint paths "
                         f"of edge lengths {list(arms)} into a single hub; "
                         f"make no other identifications or edges."),
    }


print(json.dumps(solve(1)))
