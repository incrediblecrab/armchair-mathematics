import json


def blocked_type(total, least_part, lo, hi):
    """Can every ordering of some type have a proper prefix sum in [lo, hi]?"""
    assert 0 < lo <= hi < total and hi - lo < least_part

    # At most one prefix per ordering hits the interval. If all orderings
    # hit, its index h is invariant: an adjacent swap changes only one
    # prefix sum, so it cannot move the unique hit to a different index.
    # Thus EVERY h-subset sum must lie in the interval.
    #
    # Balancing two parts x < y-1 to x+1, y-1 preserves this condition:
    # each changed subset sum lies between two old sums obtained by
    # exchanging x and y. Hence if any type of length L is blocked,
    # the balanced type of length L is itself a witness.
    for length in range(2, total // least_part + 1):
        # The average h-subset sum is h*total/length. The interval is
        # narrower than total/length, so there is at most one candidate h.
        h = (lo * length + total - 1) // total
        if h >= length or h * total > hi * length:
            continue

        q, r = divmod(total, length)  # r parts q+1, the rest q
        smallest = h * q + max(0, h - (length - r))
        largest = h * q + min(h, r)
        if lo <= smallest and largest <= hi:
            return {"q": q, "count_q": length - r, "count_q+1": r, "h": h}
    return None


def certify_cpet(n, b):
    # Read blocks from the tip of the b-arm toward the tip of the a-arm.
    # Glue the unused short-arm vertices to the hub. If this glued block
    # has weight w, it occupies positions b+1 through b+w; exactly the
    # prefix sums b+1 through b+w-1 would split it. Any ordering avoiding
    # those sums gives connected blocks in the actual spider.
    #
    # With both a 1 and a 2, use them on the two short arms. With at least
    # three 1s, use three singletons there. Either leaves an ordinary path.
    # All other types are covered by the following three residual cases.
    cases = (
        (n,     3, b + 3),  # no 1 or 2: glue both short arms
        (n - 1, 3, b + 2),  # one 1, no 2: remove the unit arm
        (n - 2, 2, b + 1),  # remove the 2-arm as a pair, or its two singletons
    )
    for total, least, hi in cases:
        witness = blocked_type(total, least, b + 1, hi)
        if witness is not None:
            raise ValueError(f"CPET certificate failed for total {total}: {witness}")


def coefficient(arms):
    """Evaluate the (3,2^k) cut sum of Theorem 4.1 without enumerating cuts."""
    n = 1 + sum(arms)
    assert n % 2 == 1
    k = (n - 3) // 2

    # Mark a vertex v in the unique odd component: this supplies its size
    # factor in Theorem 4.1. Root at v. A cut set leaves every other
    # component even iff each cut edge has an even subtree away from v.
    # With Q eligible edges the signed sum is (-1)^k (1-2)^Q.
    # Exclude an odd component of size 1: this requires all d incident
    # edges eligible and forced cut, multiplying that sum by 2^d.
    #
    # At the hub Q=sum(floor(L/2)). Moving the root across one edge flips
    # eligibility only there (n is odd), so the sign alternates with depth.
    odd_arms = sum(L % 2 for L in arms)
    hub_sign = (-1) ** (k + sum(L // 2 for L in arms))
    alternating_vertex_sum = 1 - odd_arms
    singleton_sum = (1 << len(arms)) if odd_arms == 0 else 0

    for L in arms:
        # All incident edges are eligible exactly at depths L, L-2, ...
        # on this arm. The tip contributes 2; each interior site gives 4.
        singleton_sum += (-1) ** L * (2 + 4 * ((L - 1) // 2))

    return hub_sign * (alternating_vertex_sum - singleton_sum)


def certificate(t):
    b = 2 * t + 8
    n = t * (b + 3) + 1
    a = n - b - 4
    arms = (a, b, 2, 1)
    assert a > b >= 2 and a % 2 == 1 and b % 2 == 0

    certify_cpet(n, b)
    c = coefficient(arms)
    assert c == 2 * (a - b) + 1
    leaf_neighbors = arms.count(1)

    return {
        "violates": c >= 0 and leaf_neighbors < 2,
        "parameters": f"t={t}, n={n}, k={(n - 3) // 2}",
        "value": (f"CPET=true; coefficient={c}; unique degree-4 vertex "
                  f"has {leaf_neighbors} leaf neighbor"),
        "construction": (f"Take four paths of edge lengths {arms}, identify "
                         "one endpoint of each as a common hub, and make "
                         "no other identifications or edges."),
    }


if __name__ == "__main__":
    print("Small certificate:", certificate(2)["value"])
    print(json.dumps(certificate(32)))
