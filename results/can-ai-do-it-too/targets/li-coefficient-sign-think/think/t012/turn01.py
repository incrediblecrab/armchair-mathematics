import json
from functools import lru_cache

"""
Parameter selection for S(a,b,2,1), with a odd, b even, and a > b.

The balanced two-block type requires a >= floor(n/2), hence a >= b+3.
The following obstructions rule out every even b < 12:
* If b = 2 mod 4, use all 4s except one 5 or one 3, according as
  n = 1 or 3 mod 4. Put a largest part at the center (justified below).
  The center must cover both short arms, consuming four vertices.
  With a central 5, b must be 0 or 1 mod 4; with a central 4,
  b must be a sum of 4s and at most one 3.
* If b = 4, every n >= 15 is a sum of parts in [5,7]. None fits on
  the three shorter arms, forcing a central block of size at least 8.
* If b = 8, use all 3s except one 1 or 2 when needed. The exceptional
  part must go on a short arm to make a central 3 possible. Even then
  the center has at most one vertex left for the b-arm, but b mod 3 = 2.

For b = 12, every n in [13j,15j] has a type with all parts in [13,15],
forcing a central block of size at least 16. These intervals cover
65..75 and every n >= 78. Order 63 fails on all 3s; order 77 fails on
all 7s (the center needs at least 1+1+2+(12 mod 7) = 9 vertices).
Thus 61 is the largest possible odd order, without a parameter search.
"""


def missing_types(arms):
    """Count integer partition types with no connected realization."""
    a, *short = arms
    n = 1 + sum(arms)
    empty = frozenset({(0, 0, 0)})

    # A largest part h can always be central: reorder the blocks on its
    # arm to put it next to the smaller center block, then slide their
    # boundary to exchange the two sizes. All noncentral blocks are paths.
    @lru_cache(None)
    def place(loads, s):
        out = set(loads)  # Send s to the long arm.
        for x in loads:
            for j, cap in enumerate(short):
                if x[j] + s <= cap:
                    out.add(x[:j] + (x[j] + s,) + x[j + 1:])
        return frozenset(out)

    def missing_with_largest(h):
        need = n - h - a

        @lru_cache(None)
        def count(left, least, loads):
            # Once enough fits on the short arms, every remaining part
            # can go on the long arm. Lay blocks consecutively from tips.
            if any(sum(x) >= need for x in loads):
                return 0
            if left == 0:
                return 1
            return sum(count(left - s, s, place(loads, s))
                       for s in range(least, min(h, left) + 1))

        return count(n - h, 1, empty)

    # For h >= n-a, all noncentral parts fit on the long arm alone.
    return sum(missing_with_largest(h) for h in range(1, n - a))


def coefficient(arms):
    """Compute the coefficient directly by summing proper colorings mod t^2."""
    n = 1 + sum(arms)
    k = (n - 3) // 2
    # Three color weights 2t, 1-t, -1-t give e1=0, e2=-1, e3=-2t.
    # By homogeneity, only e3*e2^k contributes to the linear term.
    colors = ((0, 2), (1, -1), (-1, -1))

    # The arm formula used for parameter selection follows from these
    # same weights. After normalization the two nonvanishing colors alone
    # contribute -1 (the bipartition sizes differ by one). A vertex given
    # color 2t contributes only if deleting it leaves all components even:
    # otherwise flipping an odd component's colors cancels the term.
    # Eligible vertices have depth of the same parity as their arm length
    # and magnitude 2^degree. An odd arm of length j contributes +2j,
    # an even arm -(2j-2); the center is ineligible. Total: 2(a-b)+1.
    def attach(parent, child):
        total = sum(x for x, dx in child)
        deriv = sum(dx for x, dx in child)
        # Exclude the child's matching color, then multiply dual numbers.
        return tuple((p * (total - x), dp * (total - x) + p * (deriv - dx))
                     for (p, dp), (x, dx) in zip(parent, child))

    root = colors
    for length in arms:
        branch = colors
        for _ in range(1, length):
            branch = attach(colors, branch)
        root = attach(root, branch)

    value, rem = divmod(sum(dx for x, dx in root), -2 * (-1) ** k)
    assert rem == 0
    return value


def certificate(a):
    arms = (a, 12, 2, 1)
    return missing_types(arms), coefficient(arms), arms.count(1)


if __name__ == "__main__":
    assert certificate(15) == (0, 7, 1)
    missing, c, leaf_neighbors = certificate(45)
    print(json.dumps({
        "violates": missing == 0 and c >= 0 and leaf_neighbors < 2,
        "parameters": "a=45, b=12, n=61",
        "value": (f"[e_(3,2^29)]X_T={c}; missing types={missing}; "
                  f"leaf neighbors of unique degree-4 vertex={leaf_neighbors}"),
        "construction": "Identify one endpoint of four otherwise disjoint "
                        "paths of 45, 12, 2, and 1 edges into a single vertex."
    }))
