import json
from functools import lru_cache
from itertools import product

import sympy as sp

x = sp.Symbol("x")
X = sp.Poly(x, x, domain="ZZ")
ONE = X**0


def poly(coeff):
    return sp.Poly.from_list(list(reversed(coeff)), x, domain="ZZ")


def block(w):
    # The cut is B|W. At least one of the two scores bordering it is unique.
    assert w[-1] == "B" and w[0] == "W"
    assert w[-2] == "B" or w[1] == "W"
    rows = tuple(i - int(b == "B") for i, b in enumerate(w, 1))
    hi = rows[-1]

    # For necklace length m, an unplayed original row of score v has size
    # m+d-v after d reverse moves. If the last score was u, the new length
    # is m+d-1-u (the size of the row just played). Thus v <= u+2.
    # Initially the virtual last score is that of the preceding bead.
    # At fixed depth d the scores reached grow by at most 2d; newly created
    # rows have size at most d and are ineligible as m tends to infinity.
    @lru_cache(None)
    def words(cards, prev):
        # By length: number of legal words, and number with one occurrence
        # of hi marked. Equal scores are indistinguishable partition parts.
        count = [1] + [0] * len(cards)
        marked = [0] * len(count)
        for j, v in enumerate(cards):
            if v > prev + 2:
                break
            if j and cards[j - 1] == v:
                continue
            c, h = words(cards[:j] + cards[j + 1:], v)
            for k, (a, b) in enumerate(zip(c, h), 1):
                count[k] += a
                marked[k] += b + (a if v == hi else 0)
        return tuple(count), tuple(marked)

    # Across a cut the gap is 2. An upward crossing must play the left
    # maximum immediately followed by the right minimum. It cannot happen
    # twice because at least one endpoint is unique. Hence a path ascends
    # through consecutive blocks and then descends, possibly skipping blocks.
    #
    # Mark the maximum used to depart a block. Any local moves after the
    # mark are made upon return from above: their first score is unrestricted,
    # exactly as if played immediately after the maximum. Thus a marked word
    # counts BOTH visits, without counting the intervening higher blocks.
    c, h = words(rows, -1)
    F = poly(h)          # Fully entered block crossed on the way up
    T = poly(c) - ONE    # Highest block reached: entered but not crossed

    # S aggregates the departure weights over all possible starting beads.
    # Each rotation starts with just a suffix of its initial block available.
    s = [0] * (len(rows) + 1)
    for j in range(len(rows)):
        prev = rows[j - 1] if j else -1
        c, h = words(rows[j:], prev)
        for k in range(len(c)):
            # If the virtual preceding row was already maximal, departure
            # before any local play is another possible mark.
            s[k] += h[k] + (c[k] if prev == hi else 0)
    words.cache_clear()
    return F, T, poly(s)


def denominator(F, T, S):
    # When all full blocks have the same F,T, unrestricted reverse paths
    # from the cycle have series G = I + S*(1+F+F^2+...)*T, where I is
    # polynomial (paths staying in the initial block). Summing over cycle
    # roots counts each level-e state once at every depth >= e, since its
    # forward trajectory is unique. Hence H=(1-x)G, and I cannot affect
    # the denominator gcd.
    d = ONE - F
    d = d.exquo(d.gcd((ONE - X) * S * T))
    return d if d.nth(0) == 1 else -d


def minimum_length(known_witness_length):
    # Finite lower-length certificate, independent of the family choice.
    # Use one whole primitive period as the block. A good cut always exists:
    # some monochromatic run has length >= 2, since alternation has period 2.
    minimum = known_witness_length
    for p in range(3, known_witness_length):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            rotations = [w[j:] + w[:j] for j in range(p)]
            if any(w >= r for r in rotations[1:]):
                continue  # Keep exactly one rotation of each primitive word.
            u = next(r for r in rotations if r[-1] == "B" and r[0] == "W"
                     and (r[-2] == "B" or r[1] == "W"))
            if denominator(*block(u)).degree() < p:
                minimum = min(minimum, p)
    return minimum


A, C = "WWBBB", "WWWBB"
q = 10**6
F, T, SA = block(A)
FC, TC, SC = block(C)
assert (F, T) == (FC, TC)
assert F == 2*X**3 + 6*X**4 + 9*X**5

# Every B|W cut is a block boundary, and C occurs exactly once, so no
# nonidentity rotation fixes this necklace. All 5q starting beads count.
D = denominator(F, T, (q - 1)*SA + SC)
assert denominator(F, T, SA + SC) == D == ONE - F

# In fact the degree is constant for every q: F goes from 0 to >1 on
# [0,1], and (1-x)*S*T is positive at the intervening root of 1-F.
assert (ONE - F).is_irreducible

p = len(A) * q
degree = int(D.degree())
smallest = minimum_length(2 * len(A))
print(json.dumps({
    "violates": degree < p,
    "parameters": f"q={q}, |P|={p}",
    "value": (f"reduced denominator = {D.as_expr()}; degree = {degree}; "
              f"minimum violating length over all primitive P = {smallest}"),
    "construction": f"Cyclic word formed by {q-1} copies of {A} followed by one {C}."
}))
