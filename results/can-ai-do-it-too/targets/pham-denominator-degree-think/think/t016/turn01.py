import json
from functools import lru_cache
from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = Poly(1, x, domain=ZZ)
ZERO = Poly(0, x, domain=ZZ)

# In a recurrent partition of necklace length M, original row j (zero-based)
# has size M-1-w_j, with w_j = j-b_j. After t reverse moves, each surviving
# original row has gained t. Removing a row of size s makes the new length s,
# so the next row must have size >= s-1: equivalently w_next <= w_last+2.
# The first move obeys the same rule with virtual w_{-1} = -1-b_{M-1}.
#
# At fixed depth d the weights can rise by at most 2d. Thus legal sizes
# remain M-O(d), while newly created rows have size O(d) and cannot be
# played as M grows. The infinite periodic supply gives the exact limit
# at every depth. Equal weights are equal parts, not distinct moves.

@lru_cache(maxsize=None)
def words(cap, last):
    """Polynomial counting local reverse words, including the empty word."""
    total = ONE
    for v, copies in enumerate(cap):
        if copies and v <= last + 2:
            rest = cap[:v] + (copies - 1,) + cap[v + 1:]
            total += X * words(rest, v)
    return total


def block(word):
    w = tuple(j - int(bead == "B") for j, bead in enumerate(word))
    assert w[0] == 0 and w[-1] == 3 and w.count(0) == w.count(3) == 1
    stays, exits = [], []
    for j in range(len(w)):  # a recurrent phase starting at this bead
        last = w[j - 1] if j else -2  # preceding block ends at 3-5
        cap = tuple(w[j:].count(v) for v in range(4))
        stay = words(cap, last)
        stays.append(stay)
        exits.append(stay - words(cap[:-1] + (0,), last))

    # The next block begins at 5. Only 3 -> 5 can cross, and the unique 3
    # is then spent: after returning left, the path cannot cross again.
    # Erasing the excursion gives exactly a local word containing 3.
    # Conversely insert the excursion immediately after 3; any return
    # jump is downward and therefore legal.
    #
    # At phase 0, entry from the preceding block forces the first move 0.
    # E counts nonempty local words there; C counts those allowing insertion.
    return sum(stays, ZERO), sum(exits, ZERO), stays[0] - ONE, exits[0]


def main():
    n = 1_000_000
    sa, ka, e, c = block("WWBBB")
    sb, kb, eb, cb = block("WWWBB")
    assert (e, c) == (eb, cb)

    # After crossing, the continuation series is E + CE + C^2 E + ...
    # regardless of block order. Only the initial phase uses a partial block.
    stays = (n - 1) * sa + sb
    exits = (n - 1) * ka + kb
    q = ONE - c

    # Each partition of level <= d determines exactly one length-d reverse
    # path from a recurrent phase, by its deterministic forward history.
    # Hence multiplying the all-path series by 1-x counts exact levels.
    raw_num = (ONE - X) * (stays * q + exits * e)

    # This also certifies persistence for every n >= 2: q has a root in
    # (0,1), where (1-x)*exits*e is positive, so irreducible q cannot cancel.
    assert q.is_irreducible and c.eval(0) == 0 and c.eval(1) > 1
    common = raw_num.gcd(q)
    num, den = raw_num.exquo(common), q.exquo(common)
    degree = int(den.degree())

    print(json.dumps({
        "violates": degree != 5 * n,
        "parameters": f"n={n}, |P|={5*n}",
        "value": f"reduced degree={degree}; H_P(x)=({num.as_expr()})/({den.as_expr()})",
        "construction": f"Cyclic word: {n-1} copies of WWBBB followed by one WWWBB."
    }))


if __name__ == "__main__":
    main()
