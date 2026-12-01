import json


def coefficient(arms):
    """Compute [e_(3,2^k)] by regrouping Theorem 4.1 at a marked vertex."""
    n = 1 + sum(arms)
    assert n % 2 == 1
    k = (n - 3) // 2

    # For a cut set F with one odd component C, |C| >= 3, the term
    # is (-1)^k * (-2)^|F| * |C|. Mark a vertex v in C to count |C|.
    # Root at v. All non-root components are even iff every cut edge
    # has an even-sized side away from v. If there are h such edges,
    # summing over their subsets gives (1-2)^h = (-1)^h.
    # Exclude C={v}: this is possible iff all incident edges qualify.
    # Forcing those edges to be cut multiplies their sum by 2^deg(v).
    #
    # At the hub h=sum(L//2); its parity flips on crossing any edge
    # because n is odd. Thus the remaining vertex signs alternate.
    odd_arms = sum(L % 2 for L in arms)
    signed_vertices = 1 - odd_arms
    signed_singletons = (1 << len(arms)) if odd_arms == 0 else 0
    for L in arms:
        # Eligible singleton sites have depth congruent to L mod 2:
        # the tip contributes 2 and each eligible interior site 4.
        signed_singletons += (-1 if L % 2 else 1) * (2 + 4 * ((L - 1) // 2))

    hub_sign = -1 if (k + sum(L // 2 for L in arms)) % 2 else 1
    return hub_sign * (signed_vertices - signed_singletons)


def blocked_types(b, w, minimum):
    """Exact obstructions for a path with an indivisible hub of weight w."""
    N = b + w + (b + 3)
    r = w - 2
    assert minimum >= w - 1 and 0 < 3 - r and 3 + r < 2 * minimum

    # A part ordering works iff no partial sum lies in I=[b+1,b+w-1].
    # Put the k parts in sorted cyclic order and try every starting boundary.
    # If all starts fail, each boundary x has another boundary in x+I.
    # These intervals are disjoint (parts >= w-1), so the matches form
    # an order-preserving bijection: each match is t boundaries ahead
    # for the same t, 1 <= t < k. Thus all cyclic t-sums belong to I.
    #
    # Sorted order includes both the smallest and largest t-subset sums.
    # Balancing two unequal parts by a unit transfer can only narrow
    # these extrema. Hence an obstruction implies one for the balanced
    # k-part type; conversely, if its two extrema lie in I, no ordering
    # of that balanced type can work.
    #
    # For a t-sum S in I, 3-r <= N-2*S <= 3+r. Averaging over starts
    # puts (k-2*t)*N/k in this interval. Since N/k >= minimum, the
    # asserted bounds force k-2*t=1. The balanced type therefore has
    # odd k and a majority size q, with j <= t minority parts of size
    # q+1 or q-1. A t-subset can contain all or none of the minority.
    # The extrema of N-2*S are q-j and q+j: blockage is exactly
    # |q-3|+j <= r, with N=k*q +/- j.
    for q in range(max(minimum, 3 - r), 3 + r + 1):
        cap = r - abs(q - 3)
        for delta in range(-cap, cap + 1):
            if delta < 0 and q == minimum:
                continue
            k, rem = divmod(N - delta, q)
            if rem == 0 and k >= 3 and k % 2 and 2 * abs(delta) < k:
                yield k, q, delta


def certificate(m):
    b = 60 * m + 12
    arms = (b + 3, b, 2, 1)
    n = 1 + sum(arms)

    # With three 1s, or a 1 and a 2, peel both short arms completely:
    # the rest is a path, which realizes any remaining type.
    # Otherwise the following cases exhaust all types:
    #   two 1s or a 2: peel the 2-arm, leaving a hub bundle of weight 2;
    #   exactly one 1, no 2: peel the leaf, leaving hub weight 3;
    #   no 1 or 2: keep both short arms with the hub, of weight 4.
    # Cutting the weighted path without splitting its hub bundle gives
    # connected blocks in the original spider.
    for w, minimum in ((2, 2), (3, 3), (4, 3)):
        bad = next(blocked_types(b, w, minimum), None)
        if bad is not None:
            raise ArithmeticError(f"CPET certificate blocked: w={w}, type={bad}")

    c = coefficient(arms)
    leaves_at_hub = arms.count(1)
    return {
        "violates": c >= 0 and leaves_at_hub < 2,
        "parameters": f"m={m}, b={b}, n={n}",
        "value": (f"CPET; [e_(3,2^{(n-3)//2})]X_T={c}; "
                  f"leaf neighbors of unique degree-4 vertex={leaves_at_hub}"),
        "construction": (f"Take four paths of edge lengths {arms}, identify "
                         "one endpoint of each to a single hub, and make "
                         "no other identifications or edges."),
    }


if __name__ == "__main__":
    assert certificate(0)["violates"]
    print(json.dumps(certificate(10**6)))
