import json
from math import gcd


def missing_without_ones(b):
    """Exact number of missing types without singletons for S(b+3,b,2,1)."""
    if b < 12 or b % 12:
        raise ValueError("This certificate uses b = 12m, m >= 1")
    n = 2 * b + 7

    # Why multiples of 12? For even b, b = 1 mod 3 loses the all-3 type;
    # b = 2 mod 3 loses (5,3,...,3), since neither long arm can be filled
    # with 3s to within the center's total slack of 1. And b = 2 mod 4
    # loses (3,4,...,4): the center must be a 4 and b cannot be filled.

    # If there is a 2, cut off the entire length-2 arm. In the remaining
    # spine order, the center and its leaf are a consecutive inseparable
    # pair. It suffices to order the remaining parts avoiding prefix b+1.
    # If every order hits b+1, permute within each side of a hit, then
    # swap the parts immediately across it. Only that prefix changes, so
    # any two parts on opposite sides must be equal. Their common size
    # (at least 2) would divide both b+1 and the remaining total n-2.
    assert gcd(b + 1, n - 2) == 1

    # Now all parts are >= 3, so both short arms belong to the center.
    # We may put a largest part M there: exchanging it with a smaller
    # central part only decreases the load on its former arm. Pack the
    # other parts from the long-arm tips. For their total R=n-M and
    # discrepancy d, the loads fit iff (R-d)/2 <= b and (R+d)/2 <= b+3,
    # equivalently 7-M <= d <= M-1.
    #
    # For M >= 6, put parts in descending order onto the lighter side.
    # The update d <- |d-part| keeps d <= M, strictly below M once a
    # smaller part is processed. If all parts equal M, n odd implies
    # an even number remain, giving d=0. The lower bound is automatic
    # for M >= 7; for M=6, R is odd, so d >= 1.
    missing3 = int(n % 3 == 0)  # No 3 can hold the four central vertices.

    # M=4: one arm must receive exactly b. After reserving the central 4,
    # write 3x+4y=R. Group the threes in fours and the fours in threes.
    # The residues x mod 4 and y mod 3 are forced. Since 12 divides b,
    # a subset totaling b exists iff there are at least b/12 packets.
    R = n - 4
    packets = (R - 3 * ((-R) % 4) - 4 * (R % 3)) // 12
    # Each split of the packets between the two kinds is one type.
    missing4 = packets + 1 if 0 <= packets < b // 12 else 0

    # M=5: need d=2 or 4. Greedy gives 0, 2 or 4. At 0, if the
    # remaining parts are nonuniform, exchange unequal parts across
    # the sides to obtain 2 or 4. For uniform remaining size t, an
    # even count forbids both discrepancies; an odd count forces t=4
    # by parity and admits d=4.
    missing5 = sum((n - 5) % (2 * t) == 0 for t in (3, 4, 5))
    return missing3 + missing4 + missing5


def coefficient(legs):
    """Theorem 4.1 with the odd component counted by a marked vertex."""
    n = 1 + sum(legs)
    k = (n - 3) // 2

    # Root at the mark. All components away from it are even iff every
    # cut has an even original subtree on its far side. Any subset of
    # these h eligible cuts works. By Thm 4.1 its weight per mark is
    # (-1)^k (-2)^#cuts, summing to (-1)^(k+h). Marking supplies the
    # odd component's size, but we must subtract odd components of size 1.
    # Isolating the root forces its incident cuts, multiplying the sum
    # by 2^degree when all those cuts are eligible (and giving 0 otherwise).
    h_center = sum(L // 2 for L in legs)
    center_sign = (-1) ** ((k + h_center) % 2)

    # Moving the root across one edge flips eligibility on just that
    # edge, hence flips the sign. Sum signs relative to the center.
    odd_legs = sum(L % 2 for L in legs)
    signed_vertices = 1 - odd_legs
    signed_isolations = 0 if odd_legs else 2 ** len(legs)
    for L in legs:
        # Eligible isolation sites are the tip and every second vertex
        # back toward (but excluding) the center; degrees are 1 and 2.
        signed_isolations += (-1) ** (L % 2) * (2 + 4 * ((L - 1) // 2))
    return center_sign * (signed_vertices - signed_isolations)


def certificate(m):
    b = 12 * m
    legs = (b + 3, b, 2, 1)
    n = 1 + sum(legs)
    missing = missing_without_ones(b)

    # Testing types without ones is exact: merge all ones into one other
    # part (or merge all parts for the all-ones type), then peel leaves
    # from that connected block to recover the requested singletons.
    cpet = missing == 0
    c = coefficient(legs)
    leaf_neighbors = legs.count(1)
    return {
        "violates": cpet and c >= 0 and leaf_neighbors < 2,
        "parameters": f"m={m}, b={b}, n={n}",
        "value": (f"missing types without ones={missing}; CPET={cpet}; "
                  f"[e_(3,2^{(n-3)//2})]X_T={c}; "
                  f"leaf neighbors at sole degree-4 vertex={leaf_neighbors}"),
        "construction": (f"From one center attach four paths of edge lengths "
                         f"{legs}, using fresh vertices for every path."),
    }


if __name__ == "__main__":
    assert certificate(1)["violates"]
    print(json.dumps(certificate(10**12 + 1)))
