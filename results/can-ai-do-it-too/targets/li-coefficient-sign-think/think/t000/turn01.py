import json
from math import lcm


def certify_cpet(a, b):
    n = a + b + 4
    assert a >= b >= 2 and n % 2 == 1

    # Keep both short arms with the hub. This gives a weighted path:
    # b unit vertices, one vertex of weight 4, then a unit vertices.
    # An ordering of parts works unless a prefix sum is in [b+1,b+3].
    # For the reverse ordering the forbidden interval is [a+1,a+3].
    assert 2 * (b + 3) < n < 2 * (a + 1)
    h = (a + 3) - (b + 1)

    # Put a largest part M across n/2: hold it back, taking other parts
    # until the next would cross n/2 (or none remain), then insert M.
    # If both orders fail, prefix sums hit both forbidden intervals.
    # The gap M across n/2 then fits between those hits, so M <= h.
    # Thus only partitions with largest part M <= h remain.

    assert h >= 5 and n % 3 != 0
    # Reserve M for the hub block. For M >= 4 it holds both short arms.
    # For M = 3 there must be a part s in {1,2}; detach the arm of
    # length s as that part. The hub and remaining short arm fit in M.
    # For M = 2 detach the length-2 arm using a spare 2, or two 1s
    # if the reserved 2 is the only 2. M = 1 is trivial.
    # In every nontrivial case the total reserved mass is at most h.

    unit = lcm(*range(1, h + 1))
    # Bundle equal remaining parts q in groups of unit/q. At most
    # unit-q vertices of size-q parts are outside complete bundles.
    loss_bound = sum(unit - q for q in range(1, h + 1))
    bundled_lower_bound = n - h - loss_bound
    assert b % unit == 0 and bundled_lower_bound >= b
    # Use b/unit bundles to tile the b-arm exactly. Extend the reserved
    # hub block along the a-arm to size M; all remaining parts tile its
    # suffix. Each block is connected by construction.
    return h, unit, bundled_lower_bound


def coefficient(arms):
    n = 1 + sum(arms)
    assert n % 2 == 1
    k = (n - 3) // 2

    # In Z[t]/(t^2), use colors of weights 1+t, -1+t, -2t.
    # Then e1=0, e2=-1, e3=2t, and all higher e_i vanish.
    # Hence [t]X = 2*(-1)^k times the requested coefficient.
    white = 1 + sum(length // 2 for length in arms)  # hub is white
    black = n - white

    # Without color 3, the two colorings contribute
    # 2*(-1)^black*(white-black) to [t]X. With color 3 at v alone,
    # swapping colors on any odd component of T-v cancels its term.
    # Otherwise all 2^deg(v) choices have the same sign, contributing
    # -2*(-1)^(black - int(v is black)) each.
    good_white = (1 << len(arms)) if all(x % 2 == 0 for x in arms) else 0
    good_black = 0
    for length in arms:
        # At distance j from the hub the outward tail must be even,
        # so j has the parity of length. The leaf has weight 2 and
        # each qualifying internal vertex has weight 4.
        weight = 2 + 4 * ((length - 1) // 2)
        if length % 2:
            good_black += weight
        else:
            good_white += weight

    sign = -1 if (black + k) % 2 else 1
    return sign * (white - black + good_black - good_white)


m = 1
d = 6 * m + 3
h = d + 2
b = h * lcm(*range(1, h + 1))
a = b + d
arms = (a, b, 2, 1)
n = 1 + sum(arms)

cutoff, unit, bundled = certify_cpet(a, b)
c = coefficient(arms)
leaf_neighbors = arms.count(1)
assert c == 2 * d + 1

print(json.dumps({
    "violates": c >= 0 and leaf_neighbors < 2,
    "parameters": f"m={m}, d={d}, a={a}, b={b}, n={n}",
    "value": (f"coefficient={c}; missing types=0; leaf neighbors of hub="
              f"{leaf_neighbors}; small-part cutoff={cutoff}, bundle size="
              f"{unit}, guaranteed bundled mass>={bundled} >= {b}"),
    "construction": (f"Take four paths of edge lengths {arms}. Identify one "
                     "endpoint of each as a common hub. All other vertices "
                     "are distinct; there are no other edges.")
}))
