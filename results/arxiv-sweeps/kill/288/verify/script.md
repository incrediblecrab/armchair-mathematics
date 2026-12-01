```python
import json
from fractions import Fraction
from itertools import product
from math import gcd, prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form


WITNESS = r'''{
  "D": 9,
  "pattern": "NF",
  "sites": ["A", "B", "C", "W", "X", "Y", "Z"],
  "points_in_site_order": [[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]],
  "subspace_definition": "For each listed group G (direct product of cyclic factors), span the vectors indexed by r in G: D^(-3/2) times the sum over u,v,w in G of the seven-site basis ket whose entry at point (i,j,k) is r+i*u+j*v+k*w in G. Encode group elements in mixed radix with the first factor least significant.",
  "codes": [
    {"cyclic_factors": [9], "matching_count": 59049, "normalized_contraction": "1/4782969"},
    {"cyclic_factors": [3,3], "matching_count": 531441, "normalized_contraction": "1/531441"}
  ],
  "invariant": "Contract three ket and three bra copies of the purification with r at R; bra site i of copy t equals ket site i of copy (t+shift[i]) mod 3.",
  "shifts_in_RABCWXYZ_order": [0,1,1,1,2,2,2,0]
}'''

SITES = "ABCWXYZ"
LINES = tuple(map(frozenset, "ABW ACX BCY AYZ BXZ CWZ WXY".split()))


def purification_words(rows, factors):
    """Enumerate (r, A, B, C, W, X, Y, Z), retaining any multiplicities."""
    words = [(0,) * len(rows)]
    place = 1
    for m in factors:
        digits = [
            tuple(place * (sum(c * x for c, x in zip(row, params)) % m)
                  for row in rows)
            for params in product(range(m), repeat=4)
        ]
        words = [tuple(a + b for a, b in zip(word, digit))
                 for word in words for digit in digits]
        place *= m
    return words


def private_sets(words, d):
    masks = range(1 << len(SITES))
    exact = [set() for _ in masks]
    for r, *physical in words:
        zeros = sum(1 << i for i, x in enumerate(physical) if x == 0)
        exact[zeros].add(r)

    # K[S] contains the secrets having a word zero on S. By additivity,
    # these are exactly the secret differences between words agreeing on S.
    K = [set().union(*(rs for z, rs in enumerate(exact) if (z & s) == s))
         for s in masks]

    # All |r><r| have the same marginal on S iff K[S] is the whole group:
    # adding a word zero on S changes the secret by a translation on the
    # complement alone. Conversely the probability of zero on S detects
    # any missing secret. A |r><r'| term survives the trace iff two words
    # agree on the complement; all amplitudes are positive, so none cancel.
    full = len(masks) - 1
    return [len(K[s]) == d and K[full ^ s] == {0} for s in masks]


def matching_diagonal(rows, shifts):
    # The 24 unknowns are (r,u,v,w) for each of three kets and three bras.
    equations = []
    for t in range(3):
        for row, shift in zip(rows, shifts):
            ket = 4 * ((t + shift) % 3)
            bra = 4 * (3 + t)
            eq = [0] * 24
            eq[ket:ket + 4] = row
            eq[bra:bra + 4] = [-c for c in row]
            equations.append(eq)
    smith = smith_normal_form(Matrix(equations), domain=ZZ)
    return [int(smith[i, i]) for i in range(24)]


def check(w):
    d, pattern = w["D"], w["pattern"]
    if not ((pattern == "NF" and d >= 3 and d % 2 == 1) or
            (pattern == "F" and d >= 4 and (d & (d - 1)) == 0)):
        return False, "The dimension is not allowed for the specified pattern."

    sites, points = w["sites"], w["points_in_site_order"]
    if (sorted(sites) != sorted(SITES) or len(points) != len(SITES) or
            any(len(p) != 3 or any(type(c) is not int for c in p) for p in points)):
        return False, "The witness does not give one integer point per site."
    point = dict(zip(sites, points))
    rows = [(1, 0, 0, 0)] + [(1, *point[s]) for s in SITES]
    shifts = w["shifts_in_RABCWXYZ_order"]
    if len(shifts) != len(rows) or any(type(s) is not int for s in shifts):
        return False, "The contraction does not specify an integer shift per site."
    if len(w["codes"]) != 2:
        return False, "The witness does not specify a pair of codes."

    diagonal = matching_diagonal(rows, shifts)
    values = []
    for code in w["codes"]:
        factors = code["cyclic_factors"]
        if any(type(m) is not int or m < 1 for m in factors) or prod(factors) != d:
            return False, "A listed group does not have the required order."

        words = purification_words(rows, factors)
        # Each r has d^3 terms. Distinct physical words give unit norms
        # with the stated amplitude, and orthogonality across logical labels.
        if len({word[1:] for word in words}) != d**4:
            return False, "The listed logical vectors lack disjoint supports of size D cubed."

        private = private_sets(words, d)
        full = len(private) - 1
        for mask, hidden in enumerate(private):
            name = "".join(s for i, s in enumerate(SITES) if mask & (1 << i))
            required = any(line.issubset(name) for line in LINES)
            if pattern == "NF" and name in ("WXY", "ABCZ"):
                required = name == "ABCZ"

            # For an isometric encoding, the exact erasure correction
            # criterion is precisely that the erased complement is private.
            if private[full ^ mask] != required:
                return False, f"The code for {factors} has the wrong recovery status on {name or 'the empty set'}."
            if not required and not hidden:
                return False, f"The code for {factors} leaks logical information on {name or 'the empty set'}."

        # Unimodular Smith operations are invertible modulo every m.
        # Each diagonal equation e*x = 0 mod m has gcd(e,m) solutions,
        # including m solutions when e=0. Cyclic factors are independent.
        matches = prod(gcd(e, m) for e in diagonal for m in factors)
        # Each of the six purified amplitudes is 1/sqrt(len(words)).
        values.append(Fraction(matches, len(words)**3))

    # Each site's copy permutation commutes with three identical local
    # unitaries. Changing the logical basis only adds a unitary at R.
    a, b = values
    if a == b:
        return False, "The recomputed contractions agree and do not certify inequivalence."
    return True, f"Both dimension-{d} codes realize {pattern}, but their local-unitary invariant values differ ({a} versus {b})."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
