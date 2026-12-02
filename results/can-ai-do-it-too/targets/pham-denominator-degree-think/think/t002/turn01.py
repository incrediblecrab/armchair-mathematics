import json
from functools import lru_cache
from itertools import product

import sympy as sp


x = sp.Symbol("x")


def poly(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), x, domain=sp.ZZ)


ZERO, ONE, X = poly([0]), poly([1]), poly([0, 1])


def block_stats(word):
    """Return a, f, U, V for a block delimited by safe cuts B|W."""
    assert word[0] == "W" and word[-1] == "B"
    n = len(word)
    sites = (-1,) + tuple(i - int(b == "B")
                          for i, b in enumerate(word, 1))
    end = sites[-1]

    # In a staircase root an original row has size M - site, up to a
    # common offset. Each surviving row gains one per reverse move.
    # After playing site s, the new length is the row's size at deletion.
    # Hence the next row meets the length-minus-one threshold iff t <= s+2.
    # At any fixed depth d, newly created ones have size <= d, whereas
    # playable rows have size M-O(d); they do not occur in the limit.
    @lru_cache(None)
    def local(left, prev):
        # u counts local words, including empty. v counts those words
        # with one marked position immediately after visiting the exit.
        u = [1] + [0] * len(left)
        v = [0] * len(u)
        for i, s in enumerate(left):
            if s > prev + 2:
                break
            if i and s == left[i - 1]:
                continue  # Equal row sizes give the same predecessor.
            uu, vv = local(left[:i] + left[i + 1:], s)
            for d, (h, k) in enumerate(zip(uu, vv), 1):
                u[d] += h
                v[d] += k
        if prev == end:
            v = [k + h for k, h in zip(v, u)]
        return tuple(u), tuple(v)

    # Offset j means that the root rotation begins with bead j+1.
    pairs = [tuple(map(poly, local(sites[j + 1:], sites[j])))
             for j in range(n)]
    local.cache_clear()
    u0, v0 = pairs[0]
    return (u0 - ONE, v0,
            sum((u for u, v in pairs), ZERO),
            sum((v for u, v in pairs), ZERO))


def reduced_function(terms):
    # The gap to the next block is exactly two. Crossing it requires the
    # left exit followed by the right entry. If either is a singleton,
    # returning left precludes crossing right again (a "safe cut").
    # Thus a walk entering the right side is uniquely a marked local
    # word with a nonempty right walk inserted at its mark. Its remaining
    # left suffix is legal because every left site is below the right side.
    #
    # At block entry the nonempty continuation therefore satisfies
    # T_i = a_i + f_i*T_next. Equal pairs (a,f) give T = a/(1-f),
    # uniquely as a formal series since f(0)=0.
    a, f = terms[0][1][:2]
    U = V = ZERO
    for count, (ai, fi, ui, vi) in terms:
        assert (ai, fi) == (a, f)
        U += count * ui
        V += count * vi

    # Summing unpruned walks over rotations gives G = U + V*T.
    # A vertex of level e occurs once at each walk length d >= e:
    # its forward trajectory uniquely determines the walk and its root.
    # Thus the level generating function from the definition is (1-x)*G.
    den = ONE - f
    num = (ONE - X) * (U * den + V * a)
    g = num.gcd(den)
    num, den = num.exquo(g), den.exquo(g)
    if den.nth(0) == -1:
        num, den = -num, -den
    assert den.nth(0) == 1
    return num, den


def least_failing_length(known_upper):
    # Finite minimality certificate, independent of the family construction.
    # Every primitive word of length >=3 has WW or BB: otherwise it is
    # alternating. Cut before a white run of length >=2 or after a black
    # run of length >=2. This gives a singleton entry or exit, respectively.
    for n in range(3, known_upper):
        seen = set()
        for mid in product("WB", repeat=n - 2):
            word = "W" + "".join(mid) + "B"
            if word[1] != "W" and word[-2] != "B":
                continue
            rotations = {word[j:] + word[:j] for j in range(n)}
            key = min(rotations)
            if len(rotations) != n or key in seen:
                continue
            seen.add(key)
            _, den = reduced_function([(1, block_stats(word))])
            if den.degree() != n:
                return n
    return known_upper


def main():
    # The unique cyclic run of three W's proves primitivity for every m>=2.
    A, B = "WWBBB", "WWWBB"
    sa, sb = block_stats(A), block_stats(B)
    assert sa[:2] == sb[:2]
    expected = poly([1, 0, 0, -2, -6, -9])
    assert ONE - sa[1] == expected
    # No cancellation for any positive multiplicities: at the positive
    # root r in (0,1), the numerator is (1-r)*V(r)*a(r) > 0.
    assert expected.is_irreducible
    assert reduced_function([(1, sa), (1, sb)])[1] == expected
    least = least_failing_length(len(A) + len(B))

    m = 1_000_000
    num, den = reduced_function([(m - 1, sa), (1, sb)])
    length = (m - 1) * len(A) + len(B)
    degree = int(den.degree())
    print(json.dumps({
        "violates": degree != length,
        "parameters": f"m={m}; |P|={length}",
        "value": (f"reduced H_P=({num.as_expr()})/({den.as_expr()}); "
                  f"denominator degree={degree}; least failing length={least}"),
        "construction": f"Read (WWBBB)^{m - 1}WWWBB cyclically; B=black, W=white."
    }))


if __name__ == "__main__":
    main()
