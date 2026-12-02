import json


def obstruction(b, h, p):
    # A path with b ordinary vertices, one vertex of weight h, then b+3
    # ordinary vertices. Expanding the weight gives the connected hub block.
    # An ordering of parts works iff no proper prefix sum is in [lo, hi].
    N = 2 * b + 3 + h
    lo, hi = b + 1, b + h - 1
    width = hi - lo

    # All parts are >= p > width, so an ordering has at most one bad prefix.
    # If every ordering is bad, adjacent swaps preserve its index m: only
    # one prefix sum changes in a swap. Thus EVERY m-part sum is in [lo, hi].
    # Balancing two unequal parts by a unit transfer can only raise the
    # smallest m-sum and lower the largest. It suffices to test balanced types.

    # For length L, the mean m-sum is m*N/L. If it lies in [lo, hi], then
    # 5-h <= (L-2*m)*N/L <= h+1. Since N/L >= p and 2*p > h+1 in
    # our three cases, L-2*m = 1 and N/L <= h+1.
    #
    # Write N = q*L+r. The balanced type has r parts q+1 and L-r parts q.
    # Its m-sum spread is min(m, r, L-r) for L=2*m+1. Hence either m is
    # small, or N is within 'width' of d*L for an integer p <= d <= h+1.
    lengths = {2 * m + 1 for m in range(1, width + 1)}
    for d in range(p, h + 2):
        for offset in range(-width, width + 1):
            L, rem = divmod(N - offset, d)
            if rem == 0:
                lengths.add(L)

    for L in sorted(lengths):
        if L < 3 or L % 2 == 0 or L * p > N:
            continue
        m = L // 2
        q, r = divmod(N, L)
        smallest = m * q + max(0, m - (L - r))
        largest = m * q + min(m, r)
        if lo <= smallest and largest <= hi:
            return L, m, smallest, largest
    return None


def certify_cpet(b):
    # If there is a 2, put it on the 2-arm. Two 1s can do the same.
    # If a 1 remains, put it on the 1-arm: the rest is an ordinary path.
    # Otherwise the hub and 1-arm give weight 2, with remaining parts >= 2.
    # With exactly one 1 and no 2, remove the 1-arm: weight 3, parts >= 3.
    # With neither 1 nor 2, keep both arms at the hub: weight 4, parts >= 3.
    for h, p in ((2, 2), (3, 3), (4, 3)):
        bad = obstruction(b, h, p)
        if bad is not None:
            raise ArithmeticError(f"CPET certificate failed: h={h}, {bad=}")


def coefficient(arms):
    n = 1 + sum(arms)
    k = (n - 3) // 2

    # In Theorem 4.1, mark a vertex r of the unique odd block to supply
    # the factor equal to its size. Each j-cut forest then has weight
    # (-1)^k * (-2)^j per mark, excluding odd blocks of size 1.
    # Root at r. All nonroot blocks are even iff every cut edge has an
    # even-sized descendant side. For M eligible edges the weight sum,
    # before excluding singletons, is (-1)^(k+M).
    # If all incident edges are eligible, forcing them cut isolates r and
    # contributes 2^deg(r) times that same sign; subtract this contribution.
    M_hub = sum(length // 2 for length in arms)
    hub_sign = -1 if (k + M_hub) % 2 else 1

    # Rerooting across one edge toggles just its eligibility (n is odd).
    # Signs relative to the hub therefore alternate along each arm.
    odd_arms = sum(length % 2 for length in arms)
    signed_vertices = 1 - odd_arms
    signed_singletons = (1 << len(arms)) if odd_arms == 0 else 0
    for length in arms:
        # Isolatable vertices on this arm are the tip and every second
        # vertex back towards (but excluding) the hub. All have the tip sign.
        tip_sign = -1 if length % 2 else 1
        signed_singletons += tip_sign * (2 + 4 * ((length - 1) // 2))
    return hub_sign * (signed_vertices - signed_singletons)


def certificate(t):
    # At the minimum gap, smaller even b=2,4,6,8,10 are ruled out by
    # (4,4,3), (5^3), (4^4,3), (5,3^6), (3^9), respectively:
    # each forces a prefix in [b+1,b+3], and neither short arm can be cut.
    b = 60 * t + 12
    arms = (b + 3, b, 2, 1)
    n = 1 + sum(arms)
    certify_cpet(b)
    c = coefficient(arms)
    leaves = arms.count(1)
    return {
        "violates": c >= 0 or leaves < 2,
        "parameters": f"t={t}, b={b}, n={n}",
        "value": (f"CPET; [e_(3,2^{(n - 3) // 2})]X_T={c}; "
                  f"unique degree-4 vertex has {leaves} leaf neighbor"),
        "construction": (f"Take four paths of lengths {arms} in edges. "
                         "Identify one endpoint of each at a common hub; "
                         "all other vertices are distinct, with no other edges."),
    }


if __name__ == "__main__":
    print(certificate(0)["value"])
    print(json.dumps(certificate(10**6)))
