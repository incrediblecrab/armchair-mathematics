```python
# arXiv:2611.01172v1, §9, p. 76:
# For colored functional digraphs, we keep the cycle weights q1 , . . . , qm fixed and nonnegative.
# In Theorem 1.5, we obtain joint coefficientwise positivity in the component intensities
# y1 , . . . , ym . It remains to establish joint coefficientwise positivity in both q and y.
#
# §1.1, pp. 3 and 5:
# A functional digraph on [n] = {1, . . . , n} is the directed graph of a map from [n] to itself:
# every vertex has out-degree one. Each weakly connected component consists of a directed
# cycle with rooted trees attached to its cyclic vertices.
#
# Definition 1.4. Fix m ≥ 1 and q = (q1 , . . . , qm ) ∈ [0, ∞)m . Assign one color ℓ ∈
# {1, . . . , m} to each component of a functional digraph. Give that component weight yℓ
# and each of its cyclic vertices weight qℓ . The weight of a colored digraph is the product
# of its component and vertex weights. Let Ψn (q; y) be the sum of these weights over all
# digraphs on [n] and all component colorings, where y = (y1 , . . . , ym ). We call Ψn (q; y) the
# colored functional digraph polynomial.
#
# Theorem 1.5 (Colored functional-digraph Hankel-total positivity). For every fixed q ∈
# [0, ∞)m , (Ψn (q; y))n≥0 is coefficientwise Hankel-totally positive jointly in y1 , . . . , ym .
#
# §1.4, pp. 10–11 (displayed mathematics linearized):
# For several variables, we use [z α ] to extract the coefficient of z1α1 · · · zdαd . We write R, Q, Z
# for the real numbers, rational numbers and integers, respectively, and put R≥0 = [0, ∞)
# and N0 = N0 = {0, 1, 2, . . .}.
#
# We write R[z] for the polynomial ring and R[[z]] for the ring of formal power series, and
# use
#   R≥0[z] = {∑_α c_α z^α : c_α ≥ 0, only finitely many c_α ≠ 0}.    (1.21)
# For polynomials or formal power series P, Q in the same indeterminates, we write P ⪰coeff Q
# when every coefficient of P − Q is nonnegative. In particular, P ⪰coeff 0 for a polynomial
# means membership in (1.21). When we assert coefficientwise positivity, we require this
# condition for every minor under consideration.
# Throughout, a matrix is totally positive (TP) if its every minor is nonnegative and
# coefficientwise totally positive if its every minor is a nonnegative coefficient polynomial.
# For a sequence of polynomials an (z), it is called coefficientwise Hankel-totally positive
# if the Hankel matrix [ai+j (z)]i,j≥0 is coefficientwise totally positive. In other words, for
# every r ≥ 1 and strictly increasing lists I = (i1 < · · · < ir ), J = (j1 < · · · < jr ),
#   det[a_{i_a+j_b}(z)]_{a,b=1}^r ∈ R≥0[z].                         (1.22)
#
# Unless a finite range is specified, we index infinite matrices by N0 .
# Empty products and determinants of size zero have value one.

import json
from collections import Counter
from itertools import combinations, permutations, product
from math import prod

PAPER_STATEMENT = "It remains to establish joint coefficientwise positivity in both q and y."
WITNESS = '''{"m": 2, "I": [0, 1], "J": [1, 2], "y_exponents": [1, 1],
              "q_exponents": [2, 2], "coefficient": -2}'''


def cycle_lengths(successor):
    visited = set()
    for start in range(len(successor)):
        position = {}
        v = start
        while v not in visited:
            position[v] = len(position)
            visited.add(v)
            v = successor[v]
        # Only a return to the current path discovers a not-yet-counted cycle.
        if v in position:
            yield len(position) - position[v]


def colored_polynomial(n, m):
    coefficients = Counter()
    for successor in product(range(n), repeat=n):
        lengths = tuple(cycle_lengths(successor))
        for colors in product(range(m), repeat=len(lengths)):
            powers = [0] * (2 * m)
            for color, length in zip(colors, lengths):
                powers[color] += 1
                powers[m + color] += length
            coefficients[tuple(powers)] += 1
    return coefficients


def minor_coefficient(rows, cols, m, target):
    sizes = {i + j for i in rows for j in cols}
    psi = {n: colored_polynomial(n, m) for n in sizes}
    totals = [0, 0]
    for perm in permutations(cols):
        parity = sum(a > b for a, b in combinations(perm, 2)) % 2
        factors = [psi[i + j].items() for i, j in zip(rows, perm)]
        for terms in product(*factors):
            powers, coefficients = zip(*terms)
            if tuple(map(sum, zip(*powers))) == target:
                totals[parity] += prod(coefficients)
    return totals[0], totals[1]


def natural_vector(v):
    return isinstance(v, list) and all(type(x) is int and x >= 0 for x in v)


def decide(w):
    m, rows, cols = w["m"], w["I"], w["J"]
    y, q = w["y_exponents"], w["q_exponents"]
    if type(m) is not int or m < 1:
        return False, "The color count is not a positive integer."
    if not (natural_vector(rows) and natural_vector(cols)
            and len(rows) == len(cols) > 0
            and all(a < b for v in (rows, cols) for a, b in zip(v, v[1:]))):
        return False, "The index lists do not specify a Hankel minor under (1.22)."
    if not (natural_vector(y) and natural_vector(q) and len(y) == len(q) == m):
        return False, "The exponent lists do not specify a monomial in the two color-weight vectors."

    even, odd = minor_coefficient(rows, cols, m, tuple(y + q))
    actual = even - odd
    fact = (f"For rows {rows} and columns {cols}, the coefficient with y-exponents {y} "
            f"and q-exponents {q} is {even} - {odd} = {actual}.")
    if type(w["coefficient"]) is not int or actual != w["coefficient"]:
        return False, fact + " This does not match the claimed integer coefficient."
    if actual >= 0:
        return False, fact + " This coefficient is nonnegative."
    return True, fact + " This rules out joint coefficientwise positivity in q and y without contradicting Theorem 1.5 for fixed q."


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
