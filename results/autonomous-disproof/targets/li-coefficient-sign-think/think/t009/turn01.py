import json
from math import lcm


def certify_cpet(b):
    a = b + 3
    n = a + b + 4
    assert b >= 2 and b % 12 == 0

    # Singleton parts can be merged away and recovered in reverse order
    # by splitting a leaf from the block that absorbed the singleton.
    # Thus assume all parts are >= 2. Their maximum M is >= 3 since n is odd.
    #
    # Put M at the hub. If a remaining 2 is available, put one on the
    # length-2 leg. Let R be the sum still to pack and d = a+b-R.
    # A subset sum in [b-d,b] or [a-d,a] suffices: put that subset on
    # the indicated arm and its complement on the other, from the tips
    # inward. The vertices left over form a connected hub block of size M.
    #
    # For d >= 2 these intervals join, covering d+4 consecutive integers.
    # Since d = M-4 (or M-2 if a 2 was set aside), this is at least M.
    # A prefix sum hits the union: start at 0 and cross its lower endpoint
    # in steps <= M. If the endpoint is nonpositive, use the empty prefix.
    #
    # This covers M >= 6, and M >= 4 with a 2. For M=3 there must be a 2
    # since 3 does not divide n. Exactly three narrow cases remain:
    for M, reserved, sizes in (
        (3, 2, (2, 3)),
        (4, 0, (3, 4)),
        (5, 0, (3, 4, 5)),
    ):
        R = n - M - reserved
        d = a + b - R
        targets = {arm - i for arm in (a, b) for i in range(d + 1)}

        # Bundle equal parts into packets of weight h. Unbundled parts
        # of size j weigh at most h-j in total. If enough packets remain,
        # fill the b-arm exactly. The waste bound is independent of b.
        h = lcm(*sizes)
        if b % h == 0 and R - sum(h - j for j in sizes) >= b:
            continue

        # In a failure, even a subset of identical parts cannot hit a
        # target. This bounds each multiplicity, hence their total weight H.
        H = 0
        for j in sizes:
            hits = [s // j for s in targets if s % j == 0]
            cap = min(hits) - 1 if hits else R // j
            H += j * cap

        # A total below H differs from H by at least the smallest part.
        # In particular, at b=12, M=5 the caps give H=27 but R=26.
        if R > H or 0 < H - R < min(sizes):
            continue
        raise ArithmeticError(f"CPET not certified: b={b}, M={M}")
    return True


def coefficient(legs):
    # Specialize the color variables to (1+t, -1+t, -2t), all others
    # zero, modulo t^2. Then e1=0, e2=-1, e3=2t. Hence [t]X equals
    # 2*(-1)^k times exactly the requested coefficient.
    n = 1 + sum(legs)
    assert n % 2 == 1 and any(L % 2 for L in legs)
    k = (n - 3) // 2

    # Put the hub in bipartition class A. The two proper colorings not
    # using the third color contribute 2*(-1)^B*(A-B) to [t]X.
    A = 1 + sum(L // 2 for L in legs)
    B = n - A
    sign = (-1) ** B
    half_linear = sign * (A - B)

    # If v alone uses -2t, the two-colorings of T-v cancel whenever a
    # component is odd. Otherwise all 2^deg(v) signs agree, with sign
    # (-1)^(B-1) for v in B and (-1)^B for v in A, before the -2 factor.
    # The hub is ineligible. On a leg, eligible distances from the hub
    # have the parity of L: one tip of weight 2, all others of weight 4.
    for L in legs:
        weight = 2 + 4 * ((L - 1) // 2)
        half_linear += sign * (weight if L % 2 else -weight)
    return (-1) ** k * half_linear


# Why b=12 is the first even candidate at a=b+3: with only 3s and 4s,
# the hub block needs at least 4, and if it is 4 both long arms must fill
# exactly. For b=1 mod 3 use all 3s; for b=2 mod 3 use two 4s and the
# rest 3s. Both obstruct packing. For b=2 mod 4 use one 3 and the rest 4s.
values = []
violations = []
for b in (12, 240):
    legs = (b + 3, b, 2, 1)
    n = 1 + sum(legs)
    cpet = certify_cpet(b)
    c = coefficient(legs)
    leaves = legs.count(1)
    violations.append(cpet and len(legs) == 4 and n % 2 == 1
                      and leaves < 2 and c >= 0)
    values.append(f"n={n}: CPET={cpet}, sole hub has {leaves} leaf neighbor, "
                  f"coefficient={c}")

print(json.dumps({
    "violates": all(violations),
    "parameters": "b=12 and b=240",
    "value": "; ".join(values),
    "construction": "Take four disjoint paths on b+3, b, 2, and 1 vertices. "
                    "Join one endpoint of each to a single new hub.",
}))
