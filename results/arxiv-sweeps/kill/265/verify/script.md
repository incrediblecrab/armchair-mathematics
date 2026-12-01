```python
import json
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import factorial, prod

import sympy as sp


WITNESS = """{
  "N": 6,
  "bidegree": [2, 1],
  "A_intersection_of": [[5, 1], [4, 2]],
  "B_sum_of_intersections": [[[3, 3]]],
  "C_intersection_of": [[2, 2, 2]],
  "character": {
    "disjoint_transpositions_1_based": [[1, 2], [3, 4], [5, 6]],
    "signs": [1, 1, 1]
  },
  "dim_character_part_of_A_intersect_B_plus_C": 7,
  "dim_character_part_of_sum_of_intersections": 4
}"""


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, length - 1):
                yield (first,) + rest


def column_basis(matrix):
    # All coefficients are rational, so exact reduction also gives the complex rank.
    reduced, pivots = matrix.T.rref()
    return reduced[:len(pivots), :].T


def join(u, v):
    return column_basis(u.row_join(v))


def meet(u, v):
    # With independent columns in u and v, (a,b) -> u*a identifies
    # the kernel of [u | -v] bijectively with the intersection.
    kernel = u.row_join(-v).nullspace()
    if not kernel:
        return sp.zeros(u.rows, 0)
    return u * sp.Matrix.hstack(*kernel)[:u.cols, :]


def check(w):
    n = w["N"]
    dx, dy = w["bidegree"]
    if n < 1 or min(dx, dy) < 0:
        raise ValueError("Invalid N or bidegree")

    # Exponent tuples list all x exponents first, then all y exponents.
    mons = [x + y for x, y in product(compositions(dx, n), compositions(dy, n))]
    index = {m: i for i, m in enumerate(mons)}
    denoms = [prod(map(factorial, m)) for m in mons]
    signed_perms = [
        (p, (-1) ** sum(a > b for a, b in combinations(p, 2)))
        for p in permutations(range(n))
    ]

    @lru_cache(maxsize=None)
    def component(shape):
        if (not shape or min(shape) < 1 or sum(shape) != n
                or any(a < b for a, b in zip(shape, shape[1:]))):
            raise ValueError(f"Not a partition of {n}: {shape}")
        cells = [(a, b) for b, width in enumerate(shape) for a in range(width)]
        numerator = prod(factorial(a) * factorial(b) for a, b in cells)
        columns, entries = {}, {}

        for p, sign in signed_perms:
            term = tuple(cells[j][0] for j in p) + tuple(cells[j][1] for j in p)
            for i, m in enumerate(mons):
                # Only the derivative with multi-index term-m can take term to m.
                delta = tuple(t - e for t, e in zip(term, m))
                if min(delta) >= 0:
                    j = columns.setdefault(delta, len(columns))
                    coeff = sign * (numerator // denoms[i])
                    entries[i, j] = entries.get((i, j), 0) + coeff

        return column_basis(sp.SparseMatrix(len(mons), len(columns), entries))

    # The derivative generators are bihomogeneous, so sums and intersections
    # can be computed within this bidegree before imposing the character.
    def intersection_of(shapes):
        return reduce(meet, (component(tuple(shape)) for shape in shapes))

    a = intersection_of(w["A_intersection_of"])
    b = reduce(join, map(intersection_of, w["B_sum_of_intersections"]))
    c = intersection_of(w["C_intersection_of"])
    left = meet(a, join(b, c))
    right = join(meet(a, b), meet(a, c))

    char = w["character"]
    pairs = char["disjoint_transpositions_1_based"]
    signs = char["signs"]
    moved = [i for pair in pairs for i in pair]
    if (len(pairs) != len(signs) or any(s not in (-1, 1) for s in signs)
            or len(set(moved)) != len(moved) or any(not 1 <= i <= n for i in moved)):
        raise ValueError("Invalid character specification")

    actions = []
    for (i, j), sign in zip(pairs, signs):
        i, j = i - 1, j - 1
        perm = list(range(n))
        perm[i], perm[j] = perm[j], perm[i]
        order = perm + [n + k for k in perm]
        rows = [index[tuple(m[k] for k in order)] for m in mons]
        actions.append((rows, sign))

    def character_dimension(u):
        # A vector u*v has the character exactly when (g*u - sign*u)*v = 0
        # for every generator g; each transposition is its own inverse.
        equations = [u.extract(rows, range(u.cols)) - sign * u
                     for rows, sign in actions]
        if not equations or not u.cols:
            return u.cols
        return u.cols - len(sp.Matrix.vstack(*equations).rref()[1])

    lc, rc = character_dimension(left), character_dimension(right)
    # The right side is always contained in the left, so dimensions decide equality.
    refutes = left.cols > right.cols
    relation = "strictly contains" if refutes else "equals"
    reason = (f"In bidegree ({dx},{dy}), the left side {relation} the right side "
              f"(dimensions {left.cols} and {right.cols}, respectively; "
              f"specified character dimensions {lc} and {rc}).")
    return {"refutes": refutes, "reason": reason}


if __name__ == "__main__":
    print(json.dumps(check(json.loads(WITNESS))))
```
