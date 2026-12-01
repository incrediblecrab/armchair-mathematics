import json
from functools import lru_cache
from itertools import product


def missing_types(arms):
    """Count integer partition types not realized by this spider."""
    a, b, c, d = arms
    short = (b, c, d)
    n = 1 + sum(arms)

    # We may put a largest part M at the hub. If it was on an arm,
    # replace it there by the old hub size and repack that arm from
    # its tip. The released vertices enlarge the hub block to M.
    # Thus the remaining parts need only pack into the four arms.
    cells = list(product(*(range(cap + 1) for cap in short)))
    strides = ((c + 1) * (d + 1), d + 1, 1)
    moves = {}
    for p in range(1, sum(short) + 1):
        moves[p] = []
        for j, (cap, stride) in enumerate(zip(short, strides)):
            if p <= cap:
                sources = sum(1 << i for i, t in enumerate(cells)
                              if t[j] + p <= cap)
                moves[p].append((sources, p * stride))

    def missing_with_largest(M):
        # A bit represents attainable loads on the three short arms.
        # All parts not used there must fit on the arm of length a.
        need = n - M - a
        accepting = sum(1 << i for i, t in enumerate(cells)
                        if sum(t) >= need)

        @lru_cache(None)
        def count(left, hi, reach):
            if reach & accepting:
                return 0  # Every completion can use the long arm.
            if left == 0:
                return 1  # One completed type, no feasible packing.
            if hi == 0:
                return 0

            # Exclude part hi, or include one copy and allow more.
            # In the inclusion branch it can go on any one arm.
            after = reach
            for sources, shift in moves[hi]:
                after |= (reach & sources) << shift
            rest = left - hi
            return (count(left, hi - 1, reach)
                    + count(rest, min(hi, rest), after))

        result = count(n - M, min(M, n - M), 1)
        count.cache_clear()
        return result

    # For larger M, all remaining parts fit on the long arm alone.
    return sum(missing_with_largest(M) for M in range(1, n - a))


def coefficient(arms):
    """Evaluate Theorem 4.1 for (3, 2^k), summing its cuts in closed form."""
    n = 1 + sum(arms)
    assert n % 2 == 1
    k = (n - 3) // 2

    # Mark a vertex r of the odd block to supply its size in Thm 4.1.
    # A cut set leaves every non-root block even iff each cut edge
    # originally had an even-sized side away from r. If there are m
    # eligible edges, their total signed weight is (-1)^k (1-2)^m.
    # Exclude singleton root blocks: they require all incident edges
    # eligible and forced cut, multiplying that weight by 2^deg(r).
    m_hub = sum(L // 2 for L in arms)
    hub_sign = (-1) ** (k + m_hub)

    # Moving r across an edge flips eligibility of just that edge
    # (n is odd). Thus root signs alternate with distance from the hub.
    alternating_vertices = 1 - sum(L % 2 for L in arms)
    singleton_weight = 2 ** len(arms) if all(L % 2 == 0 for L in arms) else 0
    for L in arms:
        # On this arm a singleton is eligible at distance j iff L-j
        # is even. The tip has weight 2, each eligible interior vertex 4.
        singleton_weight += (-1) ** L * (2 + 4 * ((L - 1) // 2))

    return hub_sign * (alternating_vertices - singleton_weight)


def certificate(a):
    arms = (a, 12, 2, 1)
    n = 1 + sum(arms)
    missing = missing_types(arms)
    coeff = coefficient(arms)
    delta = len(arms)
    leaf_neighbors = arms.count(1)
    return {
        "violates": (missing == 0 and delta == 4 and n % 2 == 1
                     and leaf_neighbors < 2 and coeff >= 0),
        "parameters": f"a={a}, b=12, n={n}",
        "value": (f"missing_types={missing}; Delta={delta}; "
                  f"leaf_neighbors_at_unique_degree_4_vertex={leaf_neighbors}; "
                  f"[e_(3,2^{(n - 3) // 2})]X_T={coeff}"),
        "construction": (f"Take four paths of edge lengths {arms}. Identify "
                         "one endpoint of each to a single hub. All other "
                         "vertices are distinct; there are no other edges.")
    }


if __name__ == "__main__":
    # Why width 12? For n = 3 mod 4 use one 3 and otherwise 4s;
    # for n = 1 mod 4 use one 5 and otherwise 4s. With the largest
    # part at the hub, the first forces b = 0 or 3 mod 4, the second
    # b = 0 or 1 mod 4. Since b is even, 4 divides b.
    # b=4 fails: every n >= 10 is a sum of parts in [5,7]. None fit
    # the short arms, yet the hub plus those arms needs 8 vertices.
    # b=8 fails: all 3s cannot cover the hub and the two shortest arms;
    # one 4 or 5 with otherwise 3s requires b mod 3 in {0,1}, not 2.

    # At b=12, the balanced two-part type requires a >= floor(n/2),
    # since cutting one edge detaches at most a vertices on its arm.
    # Thus a >= 15. For the other extreme, a type with all parts in
    # [13,15] is missing: the hub would need size at least 16.
    # Such types cover [65,75] and every n >= 78 (the intervals
    # [13j,15j] leave no gaps for j >= 6). Of the remaining odd n > 61,
    # 63 fails with all 3s; 77 fails with all 7s, since after reserving
    # the hub at least 9 vertices must fit on short arms, but only 7 can.
    print("First order:", certificate(15)["value"])
    print(json.dumps(certificate(45)))
