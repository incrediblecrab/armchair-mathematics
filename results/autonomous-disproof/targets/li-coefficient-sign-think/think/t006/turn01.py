import json
from functools import lru_cache
from itertools import product
from math import prod

SHORT = (12, 2, 1)


def missing_types(n):
    # We may put a largest part M at the hub: if it was on an arm,
    # replace it there by the old (no larger) hub part. Pack each arm
    # from its tip; all unused vertices form the new connected hub block.
    core = 1 + sum(SHORT)
    profiles = list(product(*(range(c + 1) for c in SHORT)))

    # Bit i represents the three short-arm occupancies in profiles[i].
    moves = [[] for _ in range(core)]
    for j, cap in enumerate(SHORT):
        stride = prod(c + 1 for c in SHORT[j + 1:])
        for d in range(1, cap + 1):
            valid = sum(1 << i for i, p in enumerate(profiles)
                        if p[j] + d <= cap)
            moves[d].append((valid, d * stride))

    @lru_cache(None)
    def add_part(states, d):
        result = states  # Put d on the long arm.
        for valid, shift in moves[d]:
            result |= (states & valid) << shift
        return result

    def missing_with_maximum(m):
        # The non-hub parts total n-m; the long arm holds n-core.
        fits = sum(1 << i for i, p in enumerate(profiles)
                   if sum(p) >= core - m)

        @lru_cache(None)
        def count(left, least, states):
            if states & fits:
                return 0  # Every completion now fits, using the long arm.
            if left == 0:
                return 1
            return sum(count(left - d, d, add_part(states, d))
                       for d in range(least, min(left, m) + 1))

        return count(n - m, 1, 1)  # Only (0,0,0) is initially reachable.

    # For m >= core, all non-hub parts already fit on the long arm.
    return sum(missing_with_maximum(m) for m in range(1, min(core, n + 1)))


def coefficient(arms):
    # At colors (1,-1-t,t), e1 and all e_j for j>3 vanish, e2=-1+O(t),
    # and e3=-t+O(t^2). For n=2h+1 the desired coefficient is (-1)^h [t]X.
    assert sum(d % 2 for d in arms) == 2

    # The hub's bipartition class has h vertices, the other h+1.
    # After normalization, the two colorings not using color t sum to -1
    # at first order. If v alone uses t, an odd component of T-v cancels
    # by swapping its colors. Otherwise the contribution is 2^deg(v),
    # negative in the hub's class and positive in the other class.
    # The surviving vertices are at even distance from their arm tip:
    # the tip has weight 2, and each surviving internal vertex weight 4.
    return -1 + sum(2 * d if d % 2 else -(2 * d - 2) for d in arms)


def partition_number(n):
    ways = [1] + [0] * n
    for d in range(1, n + 1):
        for s in range(d, n + 1):
            ways[s] += ways[s - d]
    return ways[n]


def certificate(long_arm):
    arms = (long_arm,) + SHORT
    n = 1 + sum(arms)
    missing = missing_types(n)
    coeff = coefficient(arms)
    leaf_neighbors = arms.count(1)
    return {
        "violates": missing == 0 and leaf_neighbors < 2 and coeff >= 0,
        "parameters": f"L={long_arm}, n={n}",
        "value": (f"missing types={missing} of {partition_number(n)}; "
                  f"leaf neighbors of unique degree-4 vertex={leaf_neighbors}; "
                  f"[e_(3,2^{(n - 3) // 2})]X={coeff}"),
        "construction": (f"Take four disjoint paths of edge lengths {arms}. "
                         "Identify one endpoint of each at a single hub. "
                         "Make no other identifications or edges.")
    }


if __name__ == "__main__":
    print("Lower endpoint, L=15:", certificate(15)["value"])
    print(json.dumps(certificate(45)))
