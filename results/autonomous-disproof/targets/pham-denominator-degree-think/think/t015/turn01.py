import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ
from sympy.polys.rings import ring

R, x = ring("x", ZZ)
one, zero = R.one, R.zero


def block_stats(word):
    # The cut is B|W. In zero-based coordinates the incoming rank is -2.
    ranks = tuple(i - int(b == "B") for i, b in enumerate(word))
    top = ranks[-1]  # greatest rank, not greatest pile size

    # Rank rule from beta: after t moves a surviving original pile has
    # size M+t-s, with M fixed by the origin. If the preceding rank was r,
    # the current pile count is M+t-1-r. Legality is exactly s <= r+2.
    # The initial pile count gives the same rule with the preceding bead's
    # rank. At fixed depth d, ranks advance by at most 2d and newly created
    # piles have size <= d, so for large powers only original piles can play.

    @lru_cache(None)
    def count(rows, last):
        # u counts words staying in this block, including the empty word.
        # t counts pairs (local prefix, local suffix) surrounding a
        # nonempty excursion into later blocks. That excursion supplies
        # its own weight. Equal ranks represent one choice, not two.
        u, t = one, zero
        for i, r in enumerate(rows):
            if r > last + 2:
                break
            if i and r == rows[i - 1]:
                continue
            cu, ct = count(rows[:i] + rows[i + 1:], r)
            u, t = u + x * cu, t + x * ct

        # The only crossing is top -> top+2. If either endpoint is a
        # singleton, a word returning to this block cannot cross again.
        # Crossing now allows any local suffix on return: its first rank
        # is unrestricted, exactly as in u when last == top.
        return u, t + u if last == top else t

    pairs = [count(ranks[j:], ranks[j - 1] if j else -2)
             for j in range(len(word))]
    count.cache_clear()
    u0, t0 = pairs[0]
    return (u0 - one, t0, sum((u for u, t in pairs), zero),
            sum((t for u, t in pairs), zero))


def reduced(a, t, sum_u, sum_t):
    # F counts nonempty paths from a fresh block. When all blocks have
    # the same boundary statistics, F = a + t*F. At an arbitrary root
    # the unpruned series is u + v*F.
    d = one - t
    # At depth j, reverse walks summed over roots count each state of
    # level <= j exactly once: its forward j-step path is unique.
    num = (one - x) * (sum_u * d + sum_t * a)
    g = num.gcd(d)
    num, d = num.exquo(g), d.exquo(g)
    return (num, d) if d[(0,)] == 1 else (-num, -d)


def first_failing_length(known_upper_bound):
    # Finite minimality check, independent of the family construction.
    # Every mixed primitive word of length >= 3 has a B|W cut with a
    # singleton endpoint: otherwise every B-run and W-run has length 1.
    for p in range(3, known_upper_bound):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            if any(w >= w[j:] + w[:j] for j in range(1, p)):
                continue  # retain exactly one rotation of each primitive word
            j = next(i for i in range(p)
                     if w[i - 1] == "B" and w[i] == "W"
                     and (w[i - 2] == "B" or w[(i + 1) % p] == "W"))
            _, d = reduced(*block_stats(w[j:] + w[:j]))
            if d.degree() != p:
                return p
    return known_upper_bound


def main():
    a, t, ua, va = block_stats("WWBBB")
    b, s, ub, vb = block_stats("WWWBB")
    assert (a, t) == (b, s)

    # For h=1,2,3 interior plays there are respectively 2,3,3 distinct
    # orders. Insert rank 3 after any of their h nonempty prefixes;
    # rank 0 was forced first. This gives the crossing polynomial.
    assert t == 2*x**3 + 6*x**4 + 9*x**5
    assert Poly((one - t).as_expr()).is_irreducible
    # 1-t has a root in (0,1); there sum_t*a is positive. Hence this
    # irreducible denominator survives for every positive block count.

    def certificate(n):
        return reduced(a, t, (n - 1)*ua + ub, (n - 1)*va + vb)

    _, small_d = certificate(2)
    assert small_d.degree() == 5
    minimum = first_failing_length(10)

    n = 10**6
    num, den = certificate(n)
    print(json.dumps({
        "violates": bool(den.degree() != 5*n),
        "parameters": f"n={n}, |P|={5*n}",
        "value": (f"reduced H=({num})/({den}); denominator degree={den.degree()}; "
                  f"first failing primitive length overall={minimum}"),
        "construction": f"Concatenate {n-1} copies of WWBBB and one WWWBB, then close cyclically."
    }))


if __name__ == "__main__":
    main()
