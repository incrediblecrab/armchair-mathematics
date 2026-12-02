import json
from math import gcd


def blocked_type(b, d, w):
    """Test all types with parts >= 3 on a path of weights 1^b, w, 1^(b+d)."""
    n = 2 * b + d + w
    left, right = b + 1, b + w - 1
    width = right - left

    # A part ordering works iff no partial sum splits the weight-w vertex,
    # i.e. hits [left, right]. Since width < 3, at most one sum can hit.
    # If every ordering hits, the hit index k is invariant under adjacent
    # swaps: only one partial sum changes, so a hit there must stay there.
    # Thus failure means ALL k-subset sums are in [left, right] for some k.
    #
    # At fixed length m it suffices to test the balanced type (parts q,q+1).
    # Transferring one unit from a largest to a smallest part differing by
    # at least two can only narrow the interval of k-subset sums.
    #
    # For a failure, the mean k*n/m is in [left, right], below n/2.
    # Hence k <= (m-1)/2 and n/m <= n-2*left = bound.
    bound = n - 2 * left
    if 2 * right >= n or left <= width * bound:
        raise ValueError("Family bounds for the compressed test do not hold")

    # Every balanced part is <= bound, so k and m-k both exceed width.
    # With r larger parts, the spread of k-sums is min(k,m-k,r,m-r).
    # Thus all but at most 'width' parts equal some h: n = m*h + delta.
    for h in range(3, bound + 1):
        for delta in range(-width, width + 1):
            m, rem = divmod(n - delta, h)
            if rem or m < 2 or 3 * m > n:
                continue
            q, r = divmod(n, m)
            # At most one k has mean in the interval, since n/m >= 3.
            k = right * m // n
            smallest = k * q + max(0, k + r - m)
            largest = k * q + min(k, r)
            if left <= smallest and largest <= right:
                return {"parts": [(q, m - r), (q + 1, r)], "hit_index": k}
    return None


def coefficient(arms):
    n = 1 + sum(arms)
    k = (n - 3) // 2

    # Theorem 4.1: mark a vertex v in the unique odd block, accounting
    # for its size. Root at v. The admissible cuts are subsets of the M
    # edges with even far-side size, except cuts leaving v a singleton.
    # Each cut edge has weight -2, with overall sign (-1)^k.
    # The subset sum is (1-2)^M. A singleton is possible exactly when
    # every incident branch is even; forcing its incident cuts subtracts
    # (-1)^M * 2^deg(v).
    #
    # At the hub M=sum(floor(L/2)); moving the root across one edge
    # toggles only that edge's parity. Sum signs relative to the hub.
    hub_M = sum(L // 2 for L in arms)
    signed_vertices = 1 - sum(L % 2 for L in arms)
    singleton_weight = 2 ** len(arms) if all(L % 2 == 0 for L in arms) else 0
    for L in arms:
        # Eligible depths are L, L-2, ... > 0. The tip contributes 2,
        # and each eligible interior vertex contributes 4, of the same sign.
        eligible = (L + 1) // 2
        sign = -1 if L % 2 else 1
        singleton_weight += sign * (2 + 4 * (eligible - 1))
    sign_at_hub = -1 if (k + hub_M) % 2 else 1
    return sign_at_hub * (signed_vertices - singleton_weight)


def certify(t):
    d = 6 * t + 3
    b = 12
    for h in range(6, d + 3):
        b = b // gcd(b, h) * h
    a = b + d
    arms = (a, b, 2, 1)
    n = 1 + sum(arms)

    # If the type contains a 2 or two 1s, use those on the length-2 arm.
    # On the remaining spider (a,b,1), a remaining 1 can take the short
    # leaf, leaving a path. Otherwise the hub and leaf form a weight-2
    # vertex. The only forbidden partial sum is b+1. By the swap argument
    # above, failure forces all k-subset sums equal, hence all parts equal
    # to some h >= 2 dividing both b+1 and the remaining order a+b+2.
    if gcd(b + 1, a + b + 2) != 1:
        raise ArithmeticError("Short-arm removal did not certify these types")

    # With exactly one 1 and no 2, peel the length-1 arm: the hub and
    # length-2 arm are forced together (w=3). With no 1 or 2, both
    # short arms are forced into the hub block (w=4).
    for w in (3, 4):
        bad = blocked_type(b, d, w)
        if bad is not None:
            raise ArithmeticError(f"Uncertified case w={w}: {bad}")

    # Why the construction scales: for t>=1 every h from 3 to d+2
    # divides b. A putative blocked type has a k-subset all equal to h,
    # so k*h must lie in [b+1,b+w-1]. This forces w=4, h=3, k*h=b+3.
    # Even one larger part breaks that upper bound, while the all-3 type
    # is impossible since 2*b+d+4 is 1 mod 3.
    c = coefficient(arms)
    leaves_at_hub = arms.count(1)
    return {
        "violates": c >= 0 and leaves_at_hub < 2,
        "parameters": f"t={t}, d={d}, b={b}, n={n}",
        "value": (f"CPET=true; [e_(3,2^{(n - 3) // 2})]X_T={c}; "
                  f"leaf neighbors of unique degree-4 vertex={leaves_at_hub}"),
        "construction": (f"Take four disjoint paths of edge lengths {arms} "
                         "and identify one endpoint of each into a single hub."),
    }


if __name__ == "__main__":
    small = certify(0)
    if not small["violates"]:
        raise ArithmeticError("The base example did not violate both statements")
    print(json.dumps(certify(2)))
