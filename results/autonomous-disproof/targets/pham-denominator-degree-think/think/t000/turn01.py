import json
from functools import lru_cache
from itertools import product

from sympy import Poly, Symbol, ZZ

x = Symbol("x")
X = Poly(x, x, domain=ZZ)


def block_stats(word):
    # Staircase plus bits, up to a common translation. The cut is B|W.
    raw = [int(c == "B") - i for i, c in enumerate(word)]
    heights = tuple(h - raw[-1] for h in raw)

    # After t moves, every surviving original row has gained t. Playing
    # a row makes its current size the new number of parts, giving the
    # threshold previous_height - 2 in original coordinates. At fixed
    # depth d this inspects only a bounded prefix as k -> infinity:
    # newly created ones have size <= d and cannot meet the threshold.
    @lru_cache(None)
    def count(rows, previous):
        f = [1] + [0] * len(rows)
        c = [0] * len(f)
        for i, h in enumerate(rows):
            if h < previous - 2:
                break
            if i and h == rows[i - 1]:
                continue  # Equal parts give the same reverse move.
            ff, cc = count(rows[:i] + rows[i + 1:], h)
            for d in range(len(ff)):
                f[d + 1] += ff[d]
                c[d + 1] += cc[d]

        # f counts upper-only walks. c counts those walks with a marked
        # slot immediately after height 0, where a nonempty lower walk
        # can be inserted. The first lower height must be -2. If either
        # 0 or -2 is a singleton, a second crossing down is impossible.
        if previous == 0:
            c = [a + b for a, b in zip(c, f)]
        return f, c

    phases = []
    for i in range(len(heights)):
        previous = heights[i - 1] if i else heights[0] + 2
        phases.append(tuple(
            Poly.from_list(v[::-1], x, domain=ZZ)
            for v in count(heights[i:], previous)
        ))
    count.cache_clear()
    f0, c0 = phases[0]
    return f0, c0, sum(f for f, c in phases), sum(c for f, c in phases)


def reduced(weighted_blocks):
    f0, c0 = weighted_blocks[0][1][:2]
    assert all(s[:2] == (f0, c0) for _, s in weighted_blocks)

    # Each phase has walk series f + c*(g_next - 1). At block starts
    # the common recurrence gives g_next - 1 = (f0 - 1)/(1 - c0).
    q = 1 - c0
    f = sum(m * s[2] for m, s in weighted_blocks)
    c = sum(m * s[3] for m, s in weighted_blocks)

    # A length-d reverse walk from the cycle identifies one endpoint
    # of level <= d, since its forward walk is unique. Difference the
    # cumulative counts to obtain the paper's exact-level series.
    numerator = (1 - X) * (f * q + c * (f0 - 1))
    common = numerator.gcd(q)
    numerator, q = numerator.exquo(common), q.exquo(common)
    return (-numerator, -q) if q.nth(0) < 0 else (numerator, q)


def least_violating_length(known_bound):
    # Separate finite minimality certificate, not used to select the family.
    # A primitive word of length >= 3 is not alternating, so some B|W
    # cut has either BB on its left or WW on its right (a singleton end).
    for p in range(3, known_bound):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            if any(w[i:] + w[:i] <= w for i in range(1, p)):
                continue  # Keep exactly the strictly least (primitive) rotations.
            i = next(i for i in range(p)
                     if w[i - 1] == "B" and w[i] == "W"
                     and (w[i - 2] == "B" or w[(i + 1) % p] == "W"))
            _, q = reduced([(1, block_stats(w[i:] + w[:i]))])
            if q.degree() < p:
                return p
    return known_bound


n = 10**9
a, b = block_stats("WWWBB"), block_stats("WWBBB")
assert a[:2] == b[:2]
assert a[1] == 2*X**3 + 6*X**4 + 9*X**5

# For every n the boundary series has a pole at the positive root of
# 1-c0 below 1. The other walk series are nonnegative there from the
# left, and the factor 1-x does not remove it.
assert (1 - a[1]).is_irreducible and a[1].eval(1) > 1
assert reduced([(1, a), (1, b)])[1].degree() < 10

num, den = reduced([(n - 1, a), (1, b)])
degree = int(den.degree())
least = least_violating_length(10)
print(json.dumps({
    "violates": degree < 5*n,
    "parameters": f"n={n}, |P|={5*n}",
    "value": (f"reduced degree={degree}; H=({num.as_expr()})/({den.as_expr()}); "
              f"least violating length in the theorem's scope={least}"),
    "construction": f"Concatenate {n-1} copies of WWWBB and one WWBBB; take modulo cyclic rotation."
}))
