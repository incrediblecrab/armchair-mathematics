```python
# Huang and Li, arXiv:2610.32879v1, §8, “Other graphs”:
#
# “For a fixed graph H and n^{−1/m₂(H)} ≪ p ≪ 1, where m₂(H) is the maximum
# 2-density of H, the lower tail for the number of copies of H is governed by
# the analogue V_H of (3), with t(U) replaced by the homomorphism density
# t(H, U) [49, 16, 17]. If H is bipartite and satisfies Sidorenko’s inequality,
# Jensen’s inequality shows that the constant graphon is always the unique
# minimizer. For nonbipartite H there is a single threshold [17], but its value
# is unknown, even for odd cycles. For H of chromatic number k, a natural guess
# is that below the threshold the minimizers are balanced SBMs with k − 1
# blocks. This is consistent with the results of Janson and Warnke [39] as
# η → 0, and for small targets it follows from the work of Kwan and Pham [50]
# when H is strictly 2-balanced and edge critical, as Chin [17] observed.”
#
# §1.2: “Let h(u) = u log u − u + 1 for u > 0 and h(0) = 1.”
#
# §1.3: “Recall that a graphon is a symmetric measurable function
# U : [0, 1]² → [0, 1].”
#
# “For a graphon U let
#     F(U) = ∬ h(U(x, y))dxdy,  t(U) = ∭ U(x, y)U(y, z)U(x, z)dxdydz,
# and for a target r ∈ (0, 1) define
#     V(r) = min{F(U) : U a graphon with t(U) ≤ r³}.                 (3)
# A minimizer at r is a graphon U with t(U) ≤ r³ and F(U) = V(r).”
#
# “Uniform deletion corresponds to the constant graphon r, which costs h(r).
# Moving towards a bipartite graph corresponds to the graphon B_{a,b} of the
# two block SBM, which equals a on [0, ½)² ∪ [½, 1]² and b elsewhere.”
#
# §1.4: “A graphon U is a two block SBM graphon if there are a measurable set
# P ⊂ [0, 1] and numbers a, d, b ∈ [0, 1] with the following property. With
# Pᶜ = [0, 1] \ P, the graphon U equals a on P × P, d on Pᶜ × Pᶜ and b on
# (P × Pᶜ) ∪ (Pᶜ × P) a.e. Such a graphon describes an SBM with two blocks
# of proportions |P| and 1 − |P|.”
#
# §2.1: “For positive functions f and g of n, we write f ≪ g and g ≫ f if
# f /g → 0 as n → ∞, and f ≍ g if f /g is bounded above and below by positive
# constants. For a measurable set S ⊂ [0, 1]ᵏ let |S| be its Lebesgue measure.”
# “Relations between kernels hold almost everywhere (a.e.) unless they are
# stated pointwise.”
# “A map φ : [0, 1] → [0, 1] is measure preserving if it is Borel measurable
# and |φ⁻¹(B)| = |B| for every Borel set B ⊂ [0, 1].”
# “For a kernel W let W^φ(x, y) = W(φ(x), φ(y)). A kernel U is a relabeling
# of W if U = W^φ a.e. for some measure preserving φ.”
#
# The comparison below allows arbitrary a,d,b on blocks of measure 1/2.
# Relabelings give the same integrals. The last sentence of the §8 quotation
# describes a known special case, not a restriction on the preceding guess.

import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import ceil, floor, prod


STATEMENT = (
    "For H of chromatic number k, a natural guess is that below the threshold "
    "the minimizers are balanced SBMs with k − 1 blocks."
)

WITNESS = r'''{
    "v": 6,
    "edges": [[1,2],[1,3],[2,3],[4,5],[4,6],[5,6],[1,4],[2,5],[3,6]],
    "k": 3,
    "r": "1/5",
    "s": "129/640",
    "masses": ["33/64","31/64"],
    "U": [["44083/2097152","29/32"],["29/32","0"]],
    "cost_upper": "140366968931055469889/295147905179352825856",
    "feasible_balanced_cost_lower": "561467875724221879557/1180591620717411303424"
}'''

SCALE = 1 << 90


def log_interval(y):
    """Rational enclosure on [1,2] from the series for 2 atanh(z)."""
    z = (y - 1) / (y + 1)
    z2 = z * z
    power = z
    total = Q(0)
    for j in range(32):
        total += 2 * power / (2 * j + 1)
        power *= z2
    # The first omitted power is z^65; bound the rest geometrically.
    return total, total + 2 * power / (65 * (1 - z2))


LOG2_LO, LOG2_HI = log_interval(Q(2))


@lru_cache(None)
def entropy(x):
    """Integer lower and upper bounds on SCALE * h(x)."""
    if x == 0:
        return SCALE, SCALE
    shift = x.denominator.bit_length() - x.numerator.bit_length()
    y = x * (1 << shift)
    if y < 1:
        y *= 2
        shift += 1
    lo, hi = log_interval(y)
    return (
        floor(SCALE * (1 - x + x * (lo - shift * LOG2_HI))),
        ceil(SCALE * (1 - x + x * (hi - shift * LOG2_LO))),
    )


def chromatic_number(n, edges):
    for k in range(1, n + 1):
        for colors in product(range(k), repeat=n):
            if all(colors[i] != colors[j] for i, j in edges):
                return k
    raise ValueError("No proper coloring of the supplied graph")


def density_data(n, edges, mass, matrix):
    density = Q(0)
    terms = Counter()
    for labels in product(range(2), repeat=n):
        weight = prod(mass[c] for c in labels)
        density += weight * prod(matrix[labels[i]][labels[j]] for i, j in edges)
        a = sum(labels[i] == labels[j] == 0 for i, j in edges)
        d = sum(labels[i] == labels[j] == 1 for i, j in edges)
        terms[a, len(edges) - a - d, d] += 1
    # For equal masses each labeling instead has weight 2^(-n).
    return density, tuple((*powers, count) for powers, count in terms.items())


def balanced_comparison(n, e, terms, target, witness_lo, witness_hi):
    """Return a strictly cheaper feasible balanced point, or certify a gap."""
    @lru_cache(None)
    def powers(i):
        return tuple(i**j for j in range(e + 1))

    @lru_cache(None)
    def limit(q):
        return ((1 << n) * q**e * target.numerator) // target.denominator

    @lru_cache(None)
    def endpoint(i, q):
        return entropy(Q(i, q))

    # Each box is [a,a+1] x [b,b+1] x [d,d+1], divided by q.
    # Exchanging equal-mass blocks permits d <= a without identifying their
    # edge values. The homomorphism polynomial has nonnegative coefficients;
    # its minimum on each box is at the lower corner.
    stack = [(0, 0, 0, 1)]
    children = tuple(product(range(2), repeat=3))
    while stack:
        a, b, d, q = stack.pop()
        ap, bp, dp = powers(a), powers(b), powers(d)
        numerator = sum(c * ap[i] * bp[j] * dp[k] for i, j, k, c in terms)
        if numerator > limit(q):
            continue

        # Since h decreases, the upper corner gives a lower bound on every
        # cost in the box, whether or not that corner is feasible.
        cost_lb4 = (endpoint(a + 1, q)[0] + 2 * endpoint(b + 1, q)[0]
                    + endpoint(d + 1, q)[0])
        if cost_lb4 > 4 * witness_hi:
            continue

        # The lower corner passed the exact feasibility test above.
        cost_ub4 = endpoint(a, q)[1] + 2 * endpoint(b, q)[1] + endpoint(d, q)[1]
        if cost_ub4 < 4 * witness_lo:
            return Q(a, q), Q(b, q), Q(d, q)

        for da, db, dd in children:
            aa, bb, dd_new = 2 * a + da, 2 * b + db, 2 * d + dd
            if dd_new <= aa:
                stack.append((aa, bb, dd_new, 2 * q))
    return None


def decide(w):
    n = w["v"]
    edges = [tuple(sorted((i - 1, j - 1))) for i, j in w["edges"]]
    if len(set(edges)) != len(edges) or any(not 0 <= i < j < n for i, j in edges):
        return False, "The edge list does not specify a simple graph on the supplied vertices."

    k = chromatic_number(n, edges)
    if k != w["k"] or k < 3:
        return False, f"The computed chromatic number is {k}, not the required nonbipartite instance."
    if k != 3:
        raise ValueError("This witness comparison is for k − 1 = 2 blocks")

    # For fixed vertex sets the induced subgraph maximizes the edge count.
    # Check an actual admissible sparse regime: p(n) = n^(-1/4).
    m2 = max(
        Q(sum(i in vertices and j in vertices for i, j in edges) - 1, size - 2)
        for size in range(3, n + 1)
        for vertices in combinations(range(n), size)
    )
    if not 0 < Q(1, 4) < 1 / m2:
        raise ArithmeticError("The selected p(n) does not certify the sparse regime")

    mass = tuple(map(Q, w["masses"]))
    matrix = tuple(tuple(map(Q, row)) for row in w["U"])
    if (len(mass) != 2 or min(mass) < 0 or sum(mass) != 1
            or len(matrix) != 2 or any(len(row) != 2 for row in matrix)
            or matrix[0][1] != matrix[1][0]
            or any(not 0 <= x <= 1 for row in matrix for x in row)):
        return False, "The supplied masses and edge values do not define the claimed graphon."

    r, s = Q(w["r"]), Q(w["s"])
    if not 0 < r < 1:
        return False, "The proposed target lies outside (0,1)."
    e = len(edges)
    target = r**e  # t(H, constant r): one factor of r per edge, not per vertex.
    density, terms = density_data(n, edges, mass, matrix)
    if density > target:
        return False, f"The exact homomorphism density {density} exceeds the target {target}."

    # Recompute the cost and its comparison; neither advertised bound is trusted.
    bounds = [
        sum(mass[i] * mass[j] * entropy(matrix[i][j])[side]
            for i, j in product(range(2), repeat=2))
        for side in range(2)
    ]
    lo, hi = floor(bounds[0]), ceil(bounds[1])
    cheaper = balanced_comparison(n, e, terms, target, lo, hi)
    if cheaper is not None:
        a, b, d = cheaper
        return False, (
            f"The balanced graphon with diagonal values {a}, {d} and cross value {b} "
            "is feasible and strictly cheaper than the proposed witness."
        )

    # Existence does not require U itself to minimize: the feasible set is
    # cut-compact (homomorphism density is cut-continuous), and F is lower
    # semicontinuous. A strict gap excludes every balanced minimizer.
    if r < s < 1 and density <= s**e and hi < entropy(s)[0]:
        phase = (
            f"The graph has chromatic number {k}, and U is feasible at {r} and beats "
            f"the constant at the larger target {s}, so {r} is strictly below the threshold."
        )
    else:
        # The constant r was included in the certified balanced comparison.
        # Its strict cost gap persists just to the right by continuity of h.
        phase = (
            f"The graph has chromatic number {k}, and feasible U beats the constant at {r}; "
            "by continuity it still beats the constant at some larger target."
        )
    return True, phase + " Every feasible equal-mass two-block SBM costs strictly more than U."


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
