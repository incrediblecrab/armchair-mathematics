from collections import Counter
from math import comb
import json

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = Poly(1, x, domain=ZZ)


def word_series(sites):
    """Count words by length, using each site at most its multiplicity."""
    ways = [1]
    for cap in Counter(sites).values():
        new = [0] * (len(ways) + cap)
        for old, count in enumerate(ways):
            for j in range(cap + 1):
                new[old + j] += count * comb(old + j, j)
        ways = new
    return Poly.from_list(ways[::-1], x, domain=ZZ)


def block_stats(block):
    # For a recurrent rotation starting just after index s, put
    # h_i = i - bit_i. In a necklace power of length M, original row j
    # has size M+s-h_(s+j), and the root has M-1+bit_s positive rows.
    # Thus the first move requires h <= h_s+2. Subsequently the new
    # length is the size just played, and every surviving row gains one,
    # so the next move requires h_next <= h_last+2. Equal sites give one
    # choice, not labelled choices. At fixed depth d only sites <= h_s+2d
    # can be reached; newly created piles have size <= d and are too
    # short to play as M tends to infinity.
    raw = [i - int(c == "B") for i, c in enumerate(block)]
    sites = [h - raw[0] for h in raw]
    assert sites[0] == 0 and sites[-1] == 3
    assert all(h in (1, 2) for h in sites[1:-1])

    # The next block starts at 5 in these coordinates. Crossing therefore
    # requires 3 -> 5. Site 3 is unique: after returning to the left
    # block one cannot cross again. A return may land on any unused site.
    #
    # For each possible seed (the index s just before a root's first row),
    # K counts histories staying local. L counts local before/after pieces
    # around a nonempty history on the right. At seed 3 both are empty
    # pieces of weight 1.
    K = L = ONE
    for i, seed in enumerate(sites[:-1]):
        u = word_series(sites[i + 1:-1])  # remaining middle sites only

        # To use 3, insert it into a j-letter middle word in j+1 slots,
        # excluding the initial slot if the seed is 0 (0 -> 3 is illegal).
        # A right-hand history, if present, goes immediately after 3.
        v = X * (X * u.diff() + int(seed != 0) * u)
        K += u + v
        L += v

        if i == 0:
            # Entry from the left forces a play at 0, of weight x.
            E = X * (u + v)
            T = X * v

    return E, T, K, L


def main():
    m = 1_000_000
    ordinary, exceptional = "WWBBB", "WWWBB"
    E, T, K1, L1 = block_stats(ordinary)
    E2, T2, K2, L2 = block_stats(exceptional)
    assert E == E2 and T == T2 and T.nth(0) == 0

    # A history entering a fresh block has series F_i = E + T*F_(i+1).
    # Since T has zero constant term and E,T are block-independent,
    # unrolling gives F_i = E/(1-T) for every block.
    q = ONE - T
    k = m * K1 + K2
    ell = m * L1 + L2

    # Summed over roots, length-d reverse paths count precisely endpoints
    # of level <= d: each endpoint has one forward path of length d.
    # Multiplication by 1-x therefore gives exact levels, not cumulative ones.
    numerator = (ONE - X) * (k * q + ell * E)
    denominator = q.exquo(q.gcd(numerator))
    if denominator.nth(0) == -1:
        denominator = -denominator
    assert denominator.nth(0) == 1

    degree = int(denominator.degree())
    length = m * len(ordinary) + len(exceptional)
    print(json.dumps({
        "violates": degree != length,
        "parameters": f"m={m}, |P|={length}",
        "value": f"reduced denominator={denominator.as_expr()}; degree={degree}",
        "construction": f"Cyclic word: {m} copies of WWBBB followed by one WWWBB."
    }))


if __name__ == "__main__":
    main()
