import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")


def poly(coeffs):
    return Poly.from_list(list(reversed(coeffs)), x, domain=ZZ)


ZERO, ONE, X = poly([0]), poly([1]), poly([0, 1])


def block(s):
    # At rotation offset r, original row i has size C - j_i, where
    # j_i = i - bit_i and C = (staircase row count) - 1 + r.
    # After h plays an unplayed original row has size C - j_i + h.
    # The new partition length equals the size just played, giving
    # j_next <= j_prev + 2. At the root the same inequality uses j_(r-1).
    # At fixed depth h, labels advance by at most 2h, so playable sizes
    # grow with the staircase; newly created ones have size at most h.
    # Thus original labels alone compute each limiting coefficient exactly.
    labels = tuple(i - int(c == "B") for i, c in enumerate(s))
    last = labels[-1]
    assert s[0] == "W" and s[-1] == "B"

    # Across a B|W cut the only forward step is last -> last+2.
    # If either endpoint is single, a walk crosses forward at most once.
    # Delete its nonempty excursion on the right: what remains is a legal
    # local word, marked just after a last label. Conversely any such mark
    # permits insertion of any right-hand walk starting at its first label:
    # the return step to a remaining local label is always legal.
    @lru_cache(None)
    def words(rest, prev):
        # a counts local words by length; b counts words with one mark.
        a = [1] + [0] * len(rest)
        b = [0] * len(a)
        for i, j in enumerate(rest):
            if j > prev + 2:
                break
            if i and j == rest[i - 1]:
                continue  # Equal parts give the same reverse move.
            aa, bb = words(rest[:i] + rest[i + 1:], j)
            for k, (v, w) in enumerate(zip(aa, bb), 1):
                a[k] += v
                b[k] += w
        if prev == last:
            b = [v + w for v, w in zip(a, b)]
        return tuple(a), tuple(b)

    A = B = ZERO
    for r in range(len(s)):
        prev = labels[r - 1] if r else -2  # Previous block ends in B.
        a, b = map(poly, words(labels[r:], prev))
        A, B = A + a, B + b
        if r == 0:
            # Entry from across the cut forces the first label, 0.
            # Its nonempty walk series satisfies F_i = U_i + T_i F_(i+1).
            U, T = a - ONE, b
    words.cache_clear()
    return U, T, A, B


def reduced(U, T, A, B):
    # When all blocks share U,T, their entry series is F = U/(1-T).
    # A+B*F counts unfolded walks from all rotations, including empty walks.
    # A partition of level d ends exactly one such walk of each length >= d
    # (follow its deterministic forward orbit). Multiply by 1-x for H_P.
    D = ONE - T
    N = (ONE - X) * (A * D + B * U)
    g = N.gcd(D)
    N, D = N.exquo(g), D.exquo(g)
    return (-N, -D) if D.eval(0) < 0 else (N, D)


def minimum_length(known_upper):
    # Exact finite minimality check, independent of the family construction.
    # Use a whole period as one block. A primitive word of length >= 3
    # is not alternating, so some B|W cut has a singleton endpoint.
    for p in range(3, known_upper):
        for letters in product("BW", repeat=p):
            s = "".join(letters)
            rotations = [s[i:] + s[:i] for i in range(p)]
            if s != min(rotations) or len(set(rotations)) != p:
                continue
            cut = next(t for t in rotations
                       if t[0] == "W" and t[-1] == "B"
                       and (t[1] == "W" or t[-2] == "B"))
            _, D = reduced(*block(cut))
            if D.degree() != p:
                return p
    return known_upper


def main():
    U, T, A0, B0 = block("WWBBB")
    U1, T1, A1, B1 = block("WWWBB")
    assert (U, T) == (U1, T1)
    assert T == poly([0, 0, 0, 2, 6, 9])
    # T reaches 1 in (0,1), where U and the marked-word sum are positive.
    # Hence this irreducible denominator cannot cancel for any m >= 2.
    assert (ONE - T).is_irreducible

    def certificate(m):
        return reduced(U, T, (m - 1) * A0 + A1, (m - 1) * B0 + B1)

    assert certificate(2)[1].degree() < 10
    least = minimum_length(10)
    m = 10**6
    N, D = certificate(m)
    print(json.dumps({
        "violates": bool(D.degree() != 5 * m),
        "parameters": f"m={m}, |P|={5*m}",
        "value": (f"reduced H_P=({N.as_expr()})/({D.as_expr()}); "
                  f"denominator degree={D.degree()}; "
                  f"minimum violating length in scope={least}"),
        "construction": (f"Concatenate {m-1} copies of WWBBB and one copy "
                         "of WWWBB, then take the cyclic rotation class. "
                         "The unique length-three W run fixes the rotation.")
    }))


if __name__ == "__main__":
    main()
