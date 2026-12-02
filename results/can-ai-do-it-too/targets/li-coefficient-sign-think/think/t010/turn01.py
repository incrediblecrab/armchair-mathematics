import json
from functools import lru_cache
from math import lcm


def types(n, cap):
    if n == 0:
        yield ()
        return
    for x in range(min(n, cap), 0, -1):
        for tail in types(n - x, x):
            yield (x,) + tail


@lru_cache(None)
def fit(parts, arms):
    # Cut whole blocks from arm tips. All unused vertices join the hub.
    if not parts:
        return True
    x = parts[0]
    return any(
        x <= a and fit(parts[1:], arms[:i] + (a - x,) + arms[i + 1:])
        for i, a in enumerate(arms)
    )


def missing_types(b, d):
    a = b + d
    arms = (a, b, 2, 1)
    n = 1 + sum(arms)
    h = d + 2

    # Reserve a largest part M for the hub. Greedily assign the others to
    # the lighter of two piles: their final difference is at most M.
    # The larger pile is thus <= floor(n/2); if M > h the smaller is <= b.
    # Lay the piles on the two long arms. The hub block has exactly size M.
    assert n // 2 <= a and (n - (h + 1)) // 2 <= b

    # Only types with largest part <= h remain. For large b, certify all
    # of them at once. First reserve blocks covering the hub and short arms:
    # - A part M >= 4 does it alone, using M-4 vertices of the a-arm.
    # - A 3 with a 1 covers the hub plus 2-arm, and the leaf separately.
    # - A 3 with a 2 covers the 2-arm separately, and uses one a-arm vertex.
    # - With only 1s and 2s, select parts totaling 4: the core is a path.
    # Pure 3s are excluded by n % 3. Reserved mass is at most h (h >= 5).
    packet = lcm(*range(1, h + 1))
    waste = sum(packet - j for j in range(1, h + 1))
    if n % 3 and b % packet == 0 and n - h - waste >= b:
        # Group remaining j's in batches of packet//j. Unbatched mass
        # of size j is at most packet-j. Take exactly b/packet batches
        # for the b-arm; everything else fits the remaining a-arm exactly.
        return 0

    # Exact small-instance certificate. A largest part can always be the
    # hub block: exchanging it with a smaller hub part only reduces the
    # load on the arm that held it.
    return sum(not fit(p[1:], arms) for p in types(n, h))


def coefficient(arms):
    n = 1 + sum(arms)
    k = (n - 3) // 2

    # By Theorem 4.1 a cut set F with one odd component C, |C| >= 3,
    # contributes (-1)^k (-2)^|F| |C|. Mark a vertex v to count |C|.
    # Rooted at v, precisely the edges with even distal subtree can be
    # cut, independently. If there are q, their signed sum is (-1)^q.
    # Subtract the singleton C={v}: it is possible iff every incident
    # edge is eligible, and forcing those cuts multiplies the sum by 2^deg(v).
    q_hub = sum(a // 2 for a in arms)
    # Rerooting across one edge flips its eligibility since n is odd.
    # Thus the sign relative to the hub alternates with depth.
    total = 1 - sum(a % 2 for a in arms)
    if all(a % 2 == 0 for a in arms):
        total -= 2 ** len(arms)
    for a in arms:
        # Singleton-eligible depths are a, a-2, ... > 0. The leaf has
        # weight 2, and the other eligible vertices have weight 4.
        total -= (-1 if a % 2 else 1) * (4 * ((a + 1) // 2) - 2)
    return -total if (k + q_hub) % 2 else total


def certificate(b, d):
    assert b >= 2 and b % 2 == 0 and d >= 3 and d % 2 == 1
    arms = (b + d, b, 2, 1)
    n = 1 + sum(arms)
    missing = missing_types(b, d)
    c = coefficient(arms)
    leaves = arms.count(1)
    return {
        "violates": missing == 0 and c >= 0 and leaves < 2,
        "parameters": f"b={b}, d={d}, n={n}",
        "value": (f"missing types={missing}; [e_(3,2^{(n-3)//2})]X_T={c}; "
                  f"leaf neighbors of unique degree-4 vertex={leaves}"),
        "construction": f"Join one hub to four disjoint paths on {arms} "
                        "vertices respectively, at one endpoint of each path."
    }


# At d=3, for types using only 3s and 4s the hub needs a 4, leaving
# the b-arm to be tiled exactly. A lone 3 among 4s forces 4 | b since
# b is even. If b=1 mod 3, pure 3s fail; if b=2 mod 3, two 4s among
# 3s leave at most one 4 for the b-arm. Thus 12 is the first candidate.
small = certificate(12, 3)
assert small["violates"]

# Unbounded positive margin: d=6t+3 excludes pure 3s, and taking
# b=h*lcm(1,...,h) makes the packet bound hold for every t >= 0.
t = 1
d = 6 * t + 3
h = d + 2
print(json.dumps(certificate(h * lcm(*range(1, h + 1)), d)))
