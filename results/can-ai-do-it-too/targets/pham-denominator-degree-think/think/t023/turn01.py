import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = Poly(1, x, domain=ZZ)
ZERO = Poly(0, x, domain=ZZ)


def block(word):
    """Return full-block statistics a, b and rotation sums C, E."""
    L = len(word)
    assert word.startswith("W") and word.endswith("B")
    slots = tuple(i - int(c == "B") for i, c in enumerate(word, 1))
    next_first = L + 1

    # For necklace length m, original row i has size m-s_i, s_i=i-b_i.
    # After t moves an unchosen original row has size m-s_i+t. The new
    # partition length is the size chosen on the preceding move, so the
    # reverse rule is precisely s_i <= previous_slot + 2. The initial
    # dummy slot is -b_0. New rows have size <= t; for fixed depth and
    # sufficiently large m they cannot play, since slots advance by <= 2.
    def moves(rows, prev):
        for j, s in enumerate(rows):
            if s > prev + 2:
                break
            if j == 0 or rows[j - 1] != s:
                yield rows[:j] + rows[j + 1:], s

    @lru_cache(None)
    def A(rows, prev):
        # Paths staying in the block, including the empty path.
        return ONE + X * sum((A(r, s) for r, s in moves(rows, prev)), ZERO)

    @lru_cache(None)
    def B(rows, prev):
        # Mark one nonempty excursion into the blocks to the right.
        # Crossing the gap requires last slot -> next first slot. If
        # either endpoint is single, a path returning left cannot cross
        # again. On return, every residual left slot is initially legal.
        stop = A(rows, next_first) if prev + 2 >= next_first else ZERO
        return stop + X * sum((B(r, s) for r, s in moves(rows, prev)), ZERO)

    cuts = []
    for j in range(L):
        prev = slots[j - 1] if j else -1
        cuts.append((A(slots[j:], prev), B(slots[j:], prev)))

    a, b = cuts[0]
    return a - ONE, b, sum((u for u, v in cuts), ZERO), sum(
        (v for u, v in cuts), ZERO
    )


def fraction(weighted_blocks):
    # At block boundaries the nonempty path series satisfies
    # h_j = a + b*h_{j+1}. With identical (a,b) and b(0)=0, every
    # h_j equals a/(1-b). Interior cuts need not have identical series.
    a, b = weighted_blocks[0][1][:2]
    C = E = ZERO
    for count, (ai, bi, ci, ei) in weighted_blocks:
        assert (ai, bi) == (a, b)
        C += count * ci
        E += count * ei

    # A reverse walk of length d from the cycle counts each partition
    # of level <= d exactly once: its forward walk is unique. Hence
    # multiply the all-walk series C + E*h by 1-x to count exact levels.
    q = ONE - b
    n = (ONE - X) * (C * q + E * a)
    g = n.gcd(q)
    n, q = n.exquo(g), q.exquo(g)
    return (n, q) if q.eval(0) == 1 else (-n, -q)


def least_length(upper):
    # Finite minimality check only; it does not select the construction.
    for p in range(3, upper):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            rotations = [w[i:] + w[:i] for i in range(p)]
            if any(v <= w for v in rotations[1:]):
                continue  # retain exactly one representative per primitive necklace

            # A primitive word of length >= 3 is not alternating. Cut
            # at B|W with a singleton last slot (BB|W) or first slot
            # (B|WW), so the marked-excursion decomposition applies.
            cut = next(v for v in rotations
                       if v[-1] == "B" and v[0] == "W"
                       and (v.endswith("BB") or v.startswith("WW")))
            a, b, _, E = block(cut)
            q = ONE - b
            # Playing all rows in order contributes x^p to b, and no
            # term can exceed degree p. Failure is exactly a positive
            # gcd degree; the C*q numerator term drops out of this test.
            assert q.degree() == p
            if q.gcd((ONE - X) * E * a).degree() > 0:
                return p
    return upper


def main():
    u, v = block("WWBBB"), block("WWWBB")
    assert u[:2] == v[:2]
    a, b = u[:2]
    assert b == 2 * X**3 + 6 * X**4 + 9 * X**5
    q = ONE - b
    # At the root of q in (0,1), (1-x)*E*a is strictly positive.
    # Irreducibility therefore rules out cancellation for every r.
    assert q.is_irreducible and q.eval(0) == 1 and q.eval(1) < 0
    assert fraction([(1, u), (1, v)])[1] == q

    r = 10**6
    n, d = fraction([(r - 1, u), (1, v)])
    minimum = least_length(10)
    print(json.dumps({
        "violates": bool(d.degree() < 5 * r),
        "parameters": f"r={r}; |P|={5*r}; least violating length={minimum}",
        "value": f"degree={d.degree()}; H_P=({n.as_expr()})/({d.as_expr()})",
        "construction": f"Concatenate {r-1} copies of WWBBB and one copy "
                        "of WWWBB, then take the cyclic rotation class."
    }))


if __name__ == "__main__":
    main()
