```python
# Khoroshkin and Makedonskyi, arXiv:2611.02749v1, §1.3:
# Conjecture 1.2. For every N there is a basis of ℂ[x_1, y_1, . . . , x_N, y_N], consisting of bihomogeneous
# polynomials, such that every Garsia–Haiman module GH^S_λ, λ ⊢ N, is spanned by a subset of this
# basis. Equivalently, the Garsia–Haiman modules GH^S_λ, λ ⊢ N, generate a distributive lattice of
# subspaces of ℂ[x_1, y_1, . . . , x_N, y_N].
#
# §2.1:
# The ground field is ℂ (any field of characteristic zero would also be fine).
# Notation 2.1. A partition λ = (λ_0 ≥ λ_1 ≥ ··· ≥ λ_l > 0) is indexed from 0; its Young diagram
# consists of the cells (a, b), 0 ≤ b ≤ l, 0 ≤ a < λ_b, drawn in the first quadrant, so that the row b
# has λ_b cells and lies along the x-axis; the cell (a, b) is attached to the monomial x^a y^b. We write
# |λ| = ∑_b λ_b.
#
# §2.3:
# Let λ ⊢ N be a Young diagram with cells (a_c, b_c), c = 1, . . . , N, and
# Δ_λ = det(x_i^{a_c} y_i^{b_c})_{i,c=1}^N ∈ ℂ[x_1, y_1, . . . , x_N, y_N].
# The Garsia–Haiman module GH^S_λ is the span of all partial derivatives of Δ_λ, and J_λ = {f :
# f(∂)Δ_λ = 0} is its annihilator ideal [GH93].
#
# Remark 1.1: “with q and t recording the degrees in x and y.”

import json
from collections import defaultdict
from functools import reduce
from itertools import chain, combinations_with_replacement, permutations, product
from math import gcd


STATEMENT = (
    "Conjecture 1.2. For every N there is a basis of ℂ[x_1, y_1, . . . , x_N, y_N], "
    "consisting of bihomogeneous polynomials, such that every Garsia–Haiman module "
    "GH^S_λ, λ ⊢ N, is spanned by a subset of this basis. Equivalently, the "
    "Garsia–Haiman modules GH^S_λ, λ ⊢ N, generate a distributive lattice of "
    "subspaces of ℂ[x_1, y_1, . . . , x_N, y_N]."
)

WITNESS = r'''{
  "N": 6, "bidegree": [2, 1],
  "A_intersection_of": [[5, 1], [4, 2]],
  "B_sum_of_intersections": [[[3, 3]]],
  "C_intersection_of": [[2, 2, 2]],
  "character": {
    "disjoint_transpositions_1_based": [[1, 2], [3, 4], [5, 6]],
    "signs": [1, 1, 1]
  },
  "dim_character_part_of_A_intersect_B_plus_C": 7,
  "dim_character_part_of_sum_of_intersections": 4
}'''


def basis(rows):
    """Integer echelon basis of the complex row span; no modular rank tests."""
    pivots = {}
    for row in rows:
        v = tuple(row)
        for j in range(len(v)):
            b = v[j]
            if not b:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            u = pivots[j]
            a = u[j]
            v = tuple(a * x - b * y for x, y in zip(v, u))
            content = reduce(gcd, v, 0)
            if not content:
                break
            if content > 1:
                v = tuple(x // content for x in v)
    return [pivots[j] for j in sorted(pivots)]


def join(*spaces):
    return basis(chain.from_iterable(spaces))


def meet(u, v):
    if not u or not v:
        return []
    width = len(u[0])
    zero = (0,) * width
    # (0,t) lies in span{(x,x), (y,0) : x in U, y in V} iff t is in U∩V.
    # The echelon rows pivoting in the second block span exactly this kernel.
    rows = basis(chain((x + x for x in u), (y + zero for y in v)))
    return [r[width:] for r in rows if not any(r[:width])]


def powers(n, degree):
    return [tuple(indices.count(i) for i in range(n))
            for indices in combinations_with_replacement(range(n), degree)]


def character_columns(n, degree, swaps, signs):
    group = []
    for bits in product((0, 1), repeat=len(swaps)):
        p = list(range(n))
        chi = 1
        for use, (a, b), sign in zip(bits, swaps, signs):
            if use:
                a, b = a - 1, b - 1
                p[a], p[b] = p[b], p[a]
                chi *= sign
        group.append((p + [n + i for i in p], chi))

    # A character vector is determined by one coefficient per monomial orbit.
    # Compute that coefficient for the unnormalized projector Σ_g χ(g)g.
    representatives = {}
    columns = []
    for x, y in product(powers(n, degree[0]), powers(n, degree[1])):
        m = x + y
        images = [(tuple(m[i] for i in p), chi) for p, chi in group]
        rep = min(t for t, _ in images)
        weight = sum(chi for t, chi in images if t == rep)
        if weight:
            j = representatives.setdefault(rep, len(representatives))
            columns.append((m, j, weight))
    return columns, len(representatives)


def diagram_component(shape, columns, width):
    cells = [(a, b) for b, length in enumerate(shape) for a in range(length)]
    n = len(cells)
    derivatives = defaultdict(lambda: [0] * width)

    # In divided-power monomials z^[e] = ∏ z_i^e_i/e_i!, every determinant
    # term has the same factorial multiplier ∏_{(a,b) in λ} a!b!, up to sign.
    # Omit this nonzero common scalar. Differentiation then only subtracts
    # exponents: a term e contributes to residual m under operator ∂^(e-m).
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for j in range(n) for i in range(j))
        sign = (-1) ** inversions
        e = tuple(cells[i][0] for i in p) + tuple(cells[i][1] for i in p)
        for m, j, weight in columns:
            if all(a >= b for a, b in zip(e, m)):
                operator = tuple(a - b for a, b in zip(e, m))
                derivatives[operator][j] += sign * weight

    return basis(derivatives.values())


def decide(w):
    n, degree = w["N"], w["bidegree"]
    a_group = w["A_intersection_of"]
    b_groups = w["B_sum_of_intersections"]
    c_group = w["C_intersection_of"]
    groups = [a_group, *b_groups, c_group]
    if not b_groups or not all(groups):
        return False, "The witness does not specify the required lattice expressions."

    shapes = {tuple(p) for group in groups for p in group}
    for p in shapes:
        if (any(type(k) is not int or k <= 0 for k in p)
                or any(a < b for a, b in zip(p, p[1:])) or sum(p) != n):
            return False, f"The diagram {p} is not a partition of {n}."
    if len(degree) != 2 or any(type(d) is not int or d < 0 for d in degree):
        return False, "The specified bidegree is not a polynomial bidegree."

    swaps = w["character"]["disjoint_transpositions_1_based"]
    signs = w["character"]["signs"]
    endpoints = list(chain.from_iterable(swaps))
    if (len(signs) != len(swaps) or any(s not in (-1, 1) for s in signs)
            or any(len(pair) != 2 for pair in swaps)
            or any(type(i) is not int or not 1 <= i <= n for i in endpoints)
            or len(set(endpoints)) != len(endpoints)):
        return False, "The listed data do not define the specified transposition character."

    # Each determinant is bihomogeneous and permuting variable pairs permutes
    # its rows. Its derivative span is therefore bigraded and group-stable.
    # Degree projection followed by character averaging preserves each such
    # space. Taking its image commutes with joins by linearity and with meets
    # because every vector in both projected spaces is already fixed by the
    # normalized projector. Thus these are components of the actual lattice.
    columns, width = character_columns(n, degree, swaps, signs)
    modules = {p: diagram_component(p, columns, width) for p in shapes}

    def intersection(group):
        return reduce(meet, (modules[tuple(p)] for p in group))

    a = intersection(a_group)
    b = join(*(intersection(group) for group in b_groups))
    c = intersection(c_group)
    left = meet(a, join(b, c))
    right = join(meet(a, b), meet(a, c))
    if len(join(left, right)) != len(left):
        raise ArithmeticError("The right side must be contained in the left side.")

    actual = (len(left), len(right))
    claimed = (w["dim_character_part_of_A_intersect_B_plus_C"],
               w["dim_character_part_of_sum_of_intersections"])
    correction = "" if actual == claimed else f" (claimed {claimed[0]} and {claimed[1]})"
    reason = (f"For N={n}, in bidegree {tuple(degree)} the specified character dimensions "
              f"of A∩(B+C) and (A∩B)+(A∩C) are {actual[0]} and {actual[1]}{correction}. ")
    if actual[0] > actual[1]:
        return True, reason + "Taking this component preserves sums and intersections, so the generated lattice is not distributive."
    return False, reason + "The two components agree, so this witness does not refute distributivity."


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
