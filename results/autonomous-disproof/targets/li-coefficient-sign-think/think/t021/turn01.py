import json
from functools import lru_cache


def large_part_cutoff(b):
    n = 2 * b + 7
    # Order the tree as: b-arm, four-vertex core (hub and short arms),
    # (b+3)-arm. Consecutive blocks are connected if no cut splits the core.
    lo, hi = b + 1, b + 3  # forbidden prefix sums
    assert 2 * hi < n  # the reflected interval lies beyond the midpoint
    h = (n - lo) - lo  # maximum distance between a forbidden cut and a reflected one

    # Put parts <= h on two piles, always adding to the lighter pile.
    # Their sums differ by at most h. Put all parts > h between the piles.
    # If any such part exists, the midpoint lies inside one (n is odd).
    # Cuts in both forbidden intervals would straddle that part at distance
    # at most h. Thus either this order or its reversal keeps the core intact.
    return h


def types(n, cap):
    if n == 0:
        yield ()
    else:
        for d in range(min(n, cap), 0, -1):
            for tail in types(n - d, d):
                yield (d,) + tail


@lru_cache(None)
def pack(parts, capacities):
    # Place non-hub blocks consecutively from each leg tip inward.
    # All unused vertices, including the hub, form one connected block.
    if not parts:
        return True
    d = parts[0]
    return any(
        pack(parts[1:], capacities[:i] + (c - d,) + capacities[i + 1:])
        for i, c in enumerate(capacities) if c >= d
    )


def maximum_avoiding_mass(cap, target):
    """Largest total of parts <= cap having no submultiset of sum target."""
    assert all(target % d == 0 for d in range(1, cap + 1))
    hit = 1 << target
    mask = 2 * hit - 1

    @lru_cache(None)
    def extend(d, sums):
        # Bit j says sum j is reachable. Try every multiplicity of d
        # until target is reachable; adding further parts cannot undo it.
        if d == 0:
            return 0
        best = added = 0
        while not (sums & hit):
            best = max(best, added + extend(d - 1, sums))
            sums = (sums | (sums << d)) & mask
            added += d
        return best

    return extend(cap, 1)


def certify_cpet(m):
    b0, step = 12, 60
    b = b0 + step * m
    base = (b0 + 3, b0, 2, 1)
    n0 = 1 + sum(base)
    h = large_part_cutoff(b)
    assert h == large_part_cutoff(b0) == 5

    # Why start at 12? With only 3s and 4s, the core needs a 4 and the
    # b-arm must be filled exactly. One 3 and otherwise 4s forces 4 | b
    # for even b. For b = 1 or 2 mod 3, respectively, all 3s or two 4s
    # and otherwise 3s are impossible. Thus 12 | b in this balanced regime.
    checked = 0
    for p in types(n0, h):
        if not pack(p[1:], base):
            raise AssertionError(f"Uncertified base type: {p}")
        checked += 1

    limit = maximum_avoiding_mass(h, step)
    assert limit < n0 + step
    # At any positive parameter, total mass is at least n0 + 2*step.
    # Remove a batch of mass step twice: even after the first removal,
    # the remaining mass exceeds limit. This reduces the parameter by one.
    # To lift a partition back, lay one removed batch along each new arm
    # extension, cutting at its attachment and between consecutive parts.
    return (b + 3, b, 2, 1), checked, limit


def coefficient(legs):
    n = 1 + sum(legs)
    assert n % 2 == 1
    k = (n - 3) // 2

    # Mark a vertex v in the unique odd block. Theorem 4.1 then gives
    # (-1)^k * (-2)^j per mark for j cuts, excluding singleton odd blocks.
    # Root at v: eligible edges are exactly those with even subtree size.
    # Any subset of them gives even non-root blocks, and conversely.
    # With M eligible edges the signed subset sum is (-1)^M. Isolating v
    # requires all incident edges eligible and cut; its signed sum is
    # then 2^deg(v) * (-1)^M and must be subtracted.
    hub_M = sum(a // 2 for a in legs)
    hub_sign = (-1) ** ((k + hub_M) % 2)

    # Moving the root across one edge flips M's parity (n is odd).
    # Thus an odd leg contributes -1 to the ordinary sign sum, an even leg 0.
    ordinary = 1 - sum(a % 2 for a in legs)
    isolated = (1 << len(legs)) if all(a % 2 == 0 for a in legs) else 0
    for a in legs:
        # All branches at a non-hub vertex are even exactly when its
        # distance from the tip is even. The tip has weight 2, interiors 4.
        isolated += (-1) ** (a % 2) * (2 + 4 * ((a - 1) // 2))
    return hub_sign * (ordinary - isolated)


m = 1_000_000
legs, checked, limit = certify_cpet(m)
value = coefficient(legs)
hub_leaves = legs.count(1)
print(f"CPET certificate: {checked} small-part base types packed; "
      f"maximum mass avoiding a 60-batch with parts <= 5 is {limit}.")
print(json.dumps({
    "violates": value >= 0 and hub_leaves < 2,
    "parameters": f"m={m}, b={legs[1]}, n={1 + sum(legs)}",
    "value": str(value),
    "construction": (
        f"Take four paths of edge lengths {legs}. Identify one endpoint "
        "of each as a common hub; make no other identifications."
    ),
}))
