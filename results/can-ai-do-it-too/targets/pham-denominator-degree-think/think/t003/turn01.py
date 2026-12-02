import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = Poly(1, x, domain=ZZ)
ZERO = Poly(0, x, domain=ZZ)


def poly(coeffs):
    return Poly.from_list(list(reversed(coeffs)), x, domain=ZZ)


def statistics(word):
    # Cut at B|W. In a necklace power of length n, original row i
    # initially has size n-h_i, where h_i = i - [bead i is B].
    # Each surviving row gains one per reverse move, and the new length
    # equals the removed size. Thus the next h is at most the last h + 2.
    # At any fixed depth d, appended ones have size <= d, while eligible
    # sizes are n-O(d), so only original rows contribute to the limit.
    assert word[-1] == "B" and word[0] == "W"
    rows = tuple(i - int(b == "B") for i, b in enumerate(word, 1))
    end = rows[-1]

    # U counts wholly local words, including the empty word.
    # V counts a local prefix and suffix separated by a marked, nonempty
    # excursion below the block. The prefix must end at 'end'; after the
    # excursion, the suffix may start anywhere. At a safe cut there is
    # at most one excursion: either 'end' or the next minimum is unique.
    @lru_cache(None)
    def count(last, rest):
        u = [1] + [0] * len(rest)
        v = [0] * len(u)
        if last == end:
            v[:] = count(end + 1, rest)[0]  # unrestricted local suffix
        for j, h in enumerate(rest):
            if h > last + 2:
                break
            if j and h == rest[j - 1]:
                continue  # equal partition parts give the same predecessor
            uc, vc = count(h, rest[:j] + rest[j + 1:])
            for k, (a, b) in enumerate(zip(uc, vc), 1):
                u[k] += a
                v[k] += b
        return tuple(u), tuple(v)

    # At rotation t the rows before t have already passed, so its
    # initial threshold is determined by the preceding coordinate.
    u0, v0 = count(-1, rows)
    vsum = poly(v0)
    for t in range(1, len(rows)):
        vsum += poly(count(rows[t - 1], rows[t:])[1])
    count.cache_clear()
    return poly(u0) - ONE, poly(v0), vsum


def reduced_denominator(a, transfer, vsum):
    # At a block entrance the nonempty-word series satisfies
    # q = a + transfer*q when all entrances have the same statistics.
    # Summing over rotations gives a polynomial plus vsum*q.
    # Multiply by (1-x) for H: a depth-d reverse path counts each
    # partition of level <= d once, by uniqueness of its forward path.
    den = ONE - transfer
    common = den.gcd((ONE - X) * a * vsum)
    den = den.exquo(common)
    return den if den.eval(0) == 1 else -den


A, C = "WWBBB", "WWWBB"
a, transfer, va = statistics(A)
ac, tc, vc = statistics(C)
assert (a, transfer) == (ac, tc)
assert transfer == 2 * X**3 + 6 * X**4 + 9 * X**5

# The positive zero in (0,1) survives: both a and vsum have nonnegative
# coefficients and are nonzero there. Irreducibility then preserves all
# five degrees for every positive block count.
Q = ONE - transfer
assert Q.is_irreducible and Q.eval(1) < 0


def family_denominator(m):
    return reduced_denominator(a, transfer, (m - 1) * va + vc)


def minimum_violating_length():
    assert family_denominator(2).degree() == 5
    for p in range(3, 10):
        for beads in product("BW", repeat=p):
            w = "".join(beads)
            rotations = [w[i:] + w[:i] for i in range(p)]
            if any(r <= w for r in rotations[1:]):
                continue  # keep one rotation of each primitive necklace
            # A primitive period >= 3 is not alternating. A run of length
            # >= 2 supplies a cut with a unique maximum on the left (BB)
            # or a unique minimum on the right (WW).
            cut = next(r for r in rotations
                       if r[-1] == "B" and r[0] == "W"
                       and (r[-2] == "B" or r[1] == "W"))
            # Treat the whole period as one block. Its transfer has
            # degree p: playing all rows in sorted order reaches the cut.
            if reduced_denominator(*statistics(cut)).degree() < p:
                return p
    return 10


m = 1_000_000
den = family_denominator(m)
degree = int(den.degree())
print(json.dumps({
    "violates": degree < 5 * m,
    "parameters": f"m={m}, |P|={5*m}",
    "value": (f"reduced denominator={den.as_expr()}; degree={degree}; "
              f"smallest violating length={minimum_violating_length()}"),
    "construction": f"Concatenate {m-1} copies of WWBBB and one WWWBB; read cyclically."
}))
