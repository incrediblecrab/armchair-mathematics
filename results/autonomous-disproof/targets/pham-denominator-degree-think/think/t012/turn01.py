from collections import Counter
from itertools import product
from math import comb
import json

from sympy import Poly, ZZ, symbols

x = symbols("x")
ONE = Poly(1, x, domain=ZZ)
ZERO = Poly(0, x, domain=ZZ)
PRUNE = Poly(1 - x, x, domain=ZZ)


def split_words(rows, previous):
    """Polynomials for legal words omitting / using the unique last row."""
    groups = sorted(Counter(rows).items())
    assert groups[-1][1] == 1
    counts = [[0] * (len(rows) + 1) for _ in range(2)]
    chosen = {}

    def insert(i, degree, ways):
        h, capacity = groups[i]
        # Insert copies of the new maximum after eligible letters or the
        # starting sentinel. Deleting these copies recovers a legal word.
        slots = (int(h - previous <= 2)
                 + chosen.get(h - 1, 0) + chosen.get(h - 2, 0))
        for c in range(1 + (capacity if slots else 0)):
            w = ways * (comb(slots + c - 1, c) if c else 1)
            if i + 1 == len(groups):
                counts[int(c != 0)][degree + c] += w
            else:
                chosen[h] = c
                insert(i + 1, degree + c, w)

    insert(0, 0, 1)
    return tuple(Poly.from_list(a[::-1], x, domain=ZZ) for a in counts)


def block_data(word):
    # A cut B? | W makes the distance from the penultimate row to
    # the next block's first row 3. The intervening row is unique.
    assert word[-2] == "B" and word[0] == "W"
    q = [i - int(b == "B") for i, b in enumerate(word)]
    sentinel = -1 - int(word[-1] == "B")

    # For a root starting at s, the staircase and last bead give the
    # first-move bound q <= q[s-1]+2. At any fixed depth, newly created
    # ones are too short to play as the necklace power tends to infinity.
    pairs = [split_words(q[s:], q[s - 1] if s else sentinel)
             for s in range(len(q))]
    skip, hit = pairs[0]
    return skip, hit, sum((h for _, h in pairs), ZERO)


def reduced_denominator(skip, hit, entrances):
    # All letters beyond a cut form one contiguous word immediately
    # after its unique cut row: there is no second way across.
    # Hence the boundary series F satisfies F = skip + hit*F.
    # Summing over starting phases gives G = polynomial + entrances*F.
    # Reverse walks of length d count each state of level <= d once
    # (its forward path is unique), so H = (1-x)*G.
    q = ONE - hit
    reduced = q.exquo(q.gcd(PRUNE * entrances * skip))
    return -reduced if reduced.nth(0) == -1 else reduced


def smallest_violating_length(known):
    # Exact finite minimality check, not used to discover the family.
    for n in range(3, known):
        for letters in product("BW", repeat=n):
            w = "".join(letters)
            rotations = [w[i:] + w[:i] for i in range(n)]
            if w != min(rotations) or len(set(rotations)) != n:
                continue
            # Without a cyclic B?W, the bits repeat with period at most 2.
            cut = next(v for v in rotations if v[-2] == "B" and v[0] == "W")
            if reduced_denominator(*block_data(cut)).degree() < n:
                return n
    return known


def main():
    s, t, e_u = block_data("WWBBB")
    s_v, t_v, e_v = block_data("WWWBB")
    assert (s, t) == (s_v, t_v)

    def family_denominator(m):
        return reduced_denominator(s, t, (m - 1) * e_u + e_v)

    assert family_denominator(2).degree() == 5
    minimum = smallest_violating_length(10)
    m = 10**6
    den = family_denominator(m)
    degree = int(den.degree())
    print(json.dumps({
        "violates": degree < 5 * m,
        "parameters": f"m={m}, |P|={5*m}",
        "value": (f"reduced denominator={den.as_expr()}; degree={degree}; "
                  f"smallest violating length in scope={minimum}"),
        "construction": f"Concatenate {m-1} copies of WWBBB and one WWWBB, "
                        "then take the cyclic rotation class."
    }))


if __name__ == "__main__":
    main()
