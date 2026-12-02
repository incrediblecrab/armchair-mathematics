import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

X = symbols("x")
x = Poly(X, X, domain=ZZ)


def polynomial(coefficients):
    return Poly.from_list(coefficients[::-1], X, domain=ZZ)


def block_statistics(word):
    # At a B|W cut, number rows from i=1 and put q_i=i-b_i.
    # In a recurrent partition the size of row i is a constant minus q_i.
    # Playing a row makes its size the new partition length and adds 1
    # to every surviving row. Thus the next key must be <= previous+2.
    # At a rotation starting at row i the initial previous key is q_{i-1},
    # by the staircase length formula; at the cut q_0=-1.
    #
    # This computes limiting coefficients exactly: at fixed depth d the
    # key increases by at most 2d. As k grows, the playable row sizes in
    # P^k therefore grow unboundedly, while newly appended ones have
    # grown to size at most d. Only the original rows can be played.
    assert word.startswith("W") and word.endswith("B")
    assert word.startswith("WW") or word.endswith("BB")
    keys = tuple(i - int(c == "B") for i, c in enumerate(word, 1))
    end = keys[-1]

    # The next block starts at key end+2. An excursion into it must
    # immediately follow key end (possibly the initial previous key).
    # At a BB|W cut the exit key is unique; at a B|WW cut the entry
    # key is unique. Either suffices to prevent a second excursion.
    # Deleting the excursion leaves a legal local word, and conversely
    # any nonempty continuation can be inserted at any such exit slot.
    @lru_cache(None)
    def local(rows, previous):
        # By length: number of local words, and total exit-key occurrences.
        count = [1] + [0] * len(rows)
        exits = [0] * len(count)
        for i, key in enumerate(rows):
            if key > previous + 2:
                break
            if i and key == rows[i - 1]:
                continue  # Equal parts give the same reverse move.
            a, b = local(rows[:i] + rows[i + 1:], key)
            for d, (ways, slots) in enumerate(zip(a, b), 1):
                count[d] += ways
                exits[d] += slots + (ways if key == end else 0)
        return count, exits

    total = slots = 0 * x
    for i in range(len(keys)):
        previous = keys[i - 1] if i else -1
        a, b = map(polynomial, local(keys[i:], previous))
        if previous == end:
            b += a  # An excursion can also precede the local word.
        if i == 0:
            entry_count, entry_slots = a, b
        total += a
        slots += b
    local.cache_clear()
    return entry_count, entry_slots, total, slots


U, V = "WWBBB", "WWWBB"
t, s, total_u, slots_u = block_statistics(U)
t_v, s_v, total_v, slots_v = block_statistics(V)
assert (t, s) == (t_v, s_v)


def family(m):
    assert m >= 2
    # If Y is the boundary series, excursion insertion gives
    # Y = t + s*(Y_next-1). Since t,s are identical at every block
    # and s(0)=0, the unique formal solution has Y-1=(t-1)/(1-s).
    total = (m - 1) * total_u + total_v
    slots = (m - 1) * slots_u + slots_v
    den = 1 - s

    # Summed over the recurrent roots, unpruned reverse walks of length
    # d count exactly the states of level <= d: each has a unique forward
    # walk of length d to a root. Taking first differences gives H.
    num = (1 - x) * (total * den + slots * (t - 1))
    common = num.gcd(den)
    num, den = num.exquo(common), den.exquo(common)
    return (-num, -den) if den.TC() < 0 else (num, den)


def least_violating_length(upper):
    # Finite minimality certificate, separate from the family construction.
    # Every shorter primitive word has a BB|W or B|WW cut: otherwise it
    # is constant or alternating. Use one whole period as a single block.
    # Its slot polynomial has degree p since playing all rows in sorted
    # key order is legal and uses the exit. Thus failure is exactly the
    # positive-degree gcd condition below.
    for p in range(3, upper):
        for letters in product("BW", repeat=p):
            word = "".join(letters)
            rotations = {word[i:] + word[:i] for i in range(p)}
            if len(rotations) != p or word != min(rotations):
                continue
            cut = min(w for w in rotations
                      if w.startswith("W") and w.endswith("B")
                      and (w.startswith("WW") or w.endswith("BB")))
            a, b, _, all_slots = block_statistics(cut)
            if (1 - b).gcd((1 - x) * all_slots * (a - 1)).degree() > 0:
                return p
    return upper


assert family(2)[1].degree() < 10
least = least_violating_length(10)
m = 10**6
num, den = family(m)
degree = int(den.degree())
print(json.dumps({
    "violates": degree != 5 * m,
    "parameters": f"m={m}, |P|={5*m}",
    "value": (f"reduced degree={degree}; "
              f"H=({num.as_expr()})/({den.as_expr()}); "
              f"least violating primitive length={least}"),
    "construction": f"Cyclic word: {m-1} copies of WWBBB followed by one WWWBB."
}))
