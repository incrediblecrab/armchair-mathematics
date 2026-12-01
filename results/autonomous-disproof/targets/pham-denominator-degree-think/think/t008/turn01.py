import json
from itertools import product
from math import factorial, prod

import sympy as sp

x = sp.Symbol("x")
X, Y = "WWBBB", "WWWBB"


def local(block, r):
    """Count reverse words confined to this block and the next boundary."""
    b = [int(ch == "B") for ch in block]

    # At phase r of a cycle of length-m words, row i > r initially
    # has size m+r-d_i, d_i=i-b_i. The partition length is m-1+b_r.
    # Hence the first depth is at most limit. Each reverse move makes
    # the chosen size the new length and adds 1 to every surviving row,
    # so subsequent depths satisfy d_next <= d_previous + 2.
    limit = r - b[r] + 2

    # At fixed word length h, selected depths rise by at most 2h.
    # Thus partition lengths are m-O(h), whereas newly created rows
    # have size at most h. Only original rows can be picked as m grows.
    depths = [i - b[i] for i in range(r + 1, 5)]
    cap = [depths.count(d) for d in (1, 2, 3)]
    assert sum(cap) == len(depths)

    miss = hit = sp.Integer(0)
    for counts in product(*(range(c + 1) for c in cap)):
        n = sum(counts)
        ways = factorial(n) // prod(factorial(c) for c in counts)
        if n:
            # All depths 1,2,3 can follow one another. Only the first
            # letter is restricted. Equal depths are identical moves.
            eligible = sum(c for d, c in enumerate(counts, 1) if d <= limit)
            ways = ways * eligible // n

        term = ways * x**n
        miss += term

        # Depth 4 is absent and depth 5 is a singleton (the next W).
        # Insert 5 either at the start if legal, or just after a 3.
        hit += term * x * (int(5 <= limit) + counts[2])

    return miss, hit


def profile(block):
    rows = [local(block, r) for r in range(5)]
    return rows[0], tuple(map(sum, zip(*rows)))


reset_x, (miss_x, hit_x) = profile(X)
reset_y, (miss_y, hit_y) = profile(Y)
assert reset_x == reset_y
a, transfer = reset_x

# To reach depths >5 one must first use 5. After returning below 5,
# one cannot cross again: 4 is absent and 5 is used up. Thus the
# entire right-hand word inserts immediately after 5 in a unique way.
# Its starting condition is phase 0 of the next block. Both block
# types give the same equation F = a + transfer*F, with transfer(0)=0.
continuation = a / (1 - transfer)


def reduced(t):
    g = t * miss_x + miss_y + (t * hit_x + hit_y) * continuation

    # Summed over all roots, length-h reverse paths count each vertex
    # of level <=h once: its forward path of length h is unique.
    # Taking first differences therefore gives exactly H_P.
    num, den = sp.fraction(sp.cancel((1 - x) * g))
    scale = den.subs(x, 0)
    return sp.expand(num / scale), sp.expand(den / scale)


t = 10**6
num, den = reduced(t)
_, first_den = reduced(1)
degree = int(sp.degree(den, x))
length = 5 * (t + 1)

print(json.dumps({
    "violates": degree != length,
    "parameters": f"t={t}, |P|={length}",
    "value": (f"reduced degree={degree}; H=({num})/({den}); "
              f"at t=1 the reduced denominator is {first_den}"),
    "construction": f"Cyclic word: {t} copies of WWBBB followed by one WWWBB."
}))
