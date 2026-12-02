import json
from math import gcd


def cpet_margin(a, b, q):
    # Use a part 2 on the length-2 leg if available, else two 1s there
    # if available. Use a remaining 1 on the length-1 leg if possible.
    # The remaining core (hub and unused short legs) has h vertices.
    # h=1 leaves a path, which realizes every remaining type.
    # For h=2,3,4 the least remaining part is respectively >=2,3,3.
    margins = []
    for h, least in ((2, 2), (3, 3), (4, 3)):
        N = a + b + h
        if least < h:
            assert h == 4 and N % 3 != 0  # rules out all parts being 3

        # In a linear ordering of the parts, any ordering with no partial
        # sum in [b+1,b+h-1] works: one block contains the entire core,
        # and the other blocks are intervals on the two long legs.
        # For a missing type, put its parts on a circle. From ANY boundary
        # we can step to another boundary at distance in [b+1,b+h-1],
        # since starting there gives another ordering that must fail.
        # After q steps the remaining arc is nonempty and contains a full
        # part, so the minimum part is at most N-q*(b+1).
        assert q * (b + h - 1) < N
        min_part_bound = N - q * (b + 1)

        # Reserve a largest part M for the core. Among the other parts
        # maximize a subset sum S <= b. If the rest do not fit on leg a,
        # then g=b-S >= M-h+1. Every unselected part z exceeds g.
        # No selected x can be smaller than z: swapping gains z-x <=
        # M-(h-1) <= g, contradicting maximality. Thus ALL parts are
        # >= g+1 >= M-h+2, so the spread is at most h-2.
        for M in range(max(h, least), min_part_bound + h - 1):
            sizes = range(max(least, M - h + 2), M + 1)
            assert all(b % s == 0 for s in sizes)

            # With b/s copies of any s, fill leg b exactly. The other
            # load is N-M-b = a+h-M <= a, so the reserved M fits.
            # Hence a missing type has at most this much mass outside M.
            max_bad_mass = sum((b // s - 1) * s for s in sizes)
            margins.append(N - M - max_bad_mass)

    return min(margins)  # positive proves exactly zero missing types


def coefficient(legs):
    n = 1 + sum(legs)
    k = (n - 3) // 2
    odd = sum(L % 2 for L in legs)
    assert odd == 2

    # Theorem 4.1: for m cuts leaving one odd block of size >=3 and
    # all others even, the weight is (-1)^k * (-2)^m * (odd size).
    # Mark a vertex r of the odd block to supply its size. The allowed
    # cuts are precisely arbitrary subsets of the E_r edges whose side
    # away from r is even. Summing (-2)^m therefore gives (-1)^E_r.
    # Exclude an isolated r: if every incident edge is allowed, forcing
    # all those cuts subtracts 2^deg(r) times the same sign.
    def sign(i):
        return 1 - 2 * (i % 2)

    # Moving r across one edge flips its sign because n is odd.
    E_hub = sum(L // 2 for L in legs)
    signed_vertices = 1 - odd  # hub plus alternating signs on each leg

    # The hub cannot be isolated by allowed cuts. At position j on leg L,
    # isolation is possible exactly when L-j is even: one leaf (weight 2)
    # and (L-1)//2 internal vertices (weight 4), all with sign (-1)^L
    # relative to the hub.
    signed_isolations = sum(sign(L) * (2 + 4 * ((L - 1) // 2))
                            for L in legs)
    return sign(k + E_hub) * (signed_vertices - signed_isolations)


q = 8
b = 1
for s in range(1, 2 * q + 4):
    b = b // gcd(b, s) * s
a = (q - 1) * (b + 3)
legs = (a, b, 2, 1)
n = 1 + sum(legs)

margin = cpet_margin(a, b, q)
if margin <= 0:
    raise ArithmeticError("Packing certificate is inconclusive")
c = coefficient(legs)
leaves_at_hub = legs.count(1)

print(json.dumps({
    "violates": c >= 0 and leaves_at_hub < 2,
    "parameters": f"q={q}, n={n}",
    "value": (f"missing_types=0; packing_margin={margin}; "
              f"degree_4_leaf_neighbors={leaves_at_hub}; "
              f"[e_(3,2^{(n - 3) // 2})]X_T={c}"),
    "construction": (f"Take four paths of edge lengths {legs}, identify "
                     "one endpoint of each as a common hub, and make no "
                     "other identifications or edges.")
}))
