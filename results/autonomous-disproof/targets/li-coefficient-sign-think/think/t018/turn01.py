import json
from functools import lru_cache

SHORT = (12, 2, 1)
CORE = 1 + sum(SHORT)


def coefficient(legs):
    # At color weights 1+t, -1+t, -2t, with t^2=0, we have
    # e1=0, e2=-1, e3=2t, and all higher e's zero.
    # Hence [t]X_T = 2*(-1)^k * [e_(3,2^k)]X_T.
    n = 1 + sum(legs)
    k = (n - 3) // 2
    a = 1 + sum(d // 2 for d in legs)  # bipartition class containing hub
    b = n - a

    # Normalize [t]X_T by 2*(-1)^b. The two colorings avoiding
    # the third color contribute a-b. If only v has the third color,
    # flipping the colors on an odd component of T-v cancels its term.
    # If all components are even, the flips instead give weight
    # -2^deg(v) for v in class A, and +2^deg(v) for v in class B.
    # Two or more uses of the third color vanish modulo t^2.
    #
    # The hub has odd legs, so is ineligible. On each leg the eligible
    # vertices are the leaf (weight 2) and every second vertex back
    # toward, but excluding, the hub (weight 4 each).
    weight_a = sum(2 * d - 2 for d in legs if d % 2 == 0)
    weight_b = sum(2 * d for d in legs if d % 2 == 1)
    return (-1) ** (b + k) * (a - b - weight_a + weight_b)


@lru_cache(None)
def place(reachable, part):
    # Each tuple is a possible load on the three short legs.
    out = set(reachable)  # leave this part on the long leg
    for x, y, z in reachable:
        if x + part <= SHORT[0]:
            out.add((x + part, y, z))
        if y + part <= SHORT[1]:
            out.add((x, y + part, z))
        if z + part <= SHORT[2]:
            out.add((x, y, z + part))
    return frozenset(out)


def missing_types(long_leg):
    n = long_leg + CORE

    # Off-hub blocks pack into leg capacities. Conversely, lay the
    # packed blocks from each leaf inward: the remainder is connected.
    # We may take a largest part s at the hub, since swapping a smaller
    # hub part with a larger packed part only reduces that leg's load.
    def with_largest(s):
        need = CORE - s

        @lru_cache(None)
        def bad(left, largest_allowed, reachable):
            # The other parts total n-s. They fit iff some short-leg
            # load is >= n-s-long_leg = need. Once reached, every
            # completion works by putting future parts on the long leg.
            if any(sum(load) >= need for load in reachable):
                return 0
            if left == 0:
                return 1
            return sum(
                bad(left - p, p, place(reachable, p))
                for p in range(1, min(left, largest_allowed) + 1)
            )

        count = bad(n - s, s, frozenset({(0, 0, 0)}))
        bad.cache_clear()
        return count

    # For s >= CORE all other parts fit on the long leg alone.
    return sum(with_largest(s) for s in range(1, CORE))


def certify(long_leg):
    legs = (long_leg,) + SHORT
    n = 1 + sum(legs)
    missing = missing_types(long_leg)
    c = coefficient(legs)
    leaves_at_hub = legs.count(1)
    violates_both = (
        n % 2 == 1 and len(legs) == 4 and missing == 0
        and c >= 0 and leaves_at_hub < 2
    )
    return violates_both, (
        f"n={n}: missing_types={missing}, "
        f"[e_(3,2^{(n - 3) // 2})]X_T={c}, "
        f"leaf_neighbors_of_unique_degree_4_vertex={leaves_at_hub}"
    )


if __name__ == "__main__":
    results = [certify(L) for L in (15, 45)]
    print(json.dumps({
        "violates": all(ok for ok, _ in results),
        "parameters": "L=15 and L=45; n=L+16",
        "value": "; ".join(value for _, value in results),
        "construction": (
            "Take four disjoint paths on L, 12, 2, and 1 vertices. "
            "Add one new hub and join it to one endpoint of each path. "
            "There are no other edges."
        ),
    }))
