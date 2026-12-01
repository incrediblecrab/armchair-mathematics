```python
# Song and Cao, arXiv:2610.18905v2, §II.A, after Theorem 1:
# “For D ≥ 3 we do not know whether the codes of Theorem 1 are unique up to local unitaries.”
#
# Supplementary Note 10.7:
# “For D = 2ᵏ with k ≥ 2 the automorphisms of GF(2)²ᵏ need not preserve the
# symplectic form, and we do not know whether the codes are unique up to local
# unitaries; nor do we know it for ΓNF.”
#
# Theorem 1:
# “Let D ≥ 2, and consider codes that encode one qudit of dimension D into
# seven qudits of dimension D, one at each point of the Fano plane. A code
# that corrects the erasure of every set of sites that contains no line exists
# if and only if D is a power of 2, and one that corrects the erasure of every
# set of sites outside ΓNF exists if and only if D is odd; such codes have
# exactly the recovery pattern ΓF, respectively ΓNF.”
#
# §II.A:
# “In Theorem 1 below, D is the dimension of the encoded system and of every
# site, with nothing else assumed about them; d is the dimension of qudits of
# which a site may hold several, such as the Z_d qudits of stabilizer codes
# and states.”
# “Label seven sites by the nonzero points of GF(2)³: A, B and C are 100,
# 010 and 001, then W, X and Y are 110, 101 and 011, and Z is 111. The
# seven lines of the Fano plane are ABW, ACX, BCY, AYZ, BXZ, CWZ and WXY,
# and every point lies on three of them (Fig. 1a).”
# “Put R at the origin of the cube {0, 1}³ and the seven players at the
# other vertices, labeled as above.”
# “Its access structure ΓF is the recovery pattern of Steane’s code: a
# set of players is authorized exactly when it contains a line of the Fano
# plane.”
# “Let a reference system R be maximally entangled with the encoded system,
# and let a system E purify the joint state of R and the sites (E is trivial
# for a code and allows mixed encodings). A set T of sites is authorized if
# I(R; T) = 2S(R), so that it can recover the encoded state, and unauthorized
# if I(R; T) = 0, so that it learns nothing about it; for a code, the erasure
# of an unauthorized set is correctable [6].”
# “Logarithms are to base 2.”
#
# Supplementary Note 10.1:
# “The access structures differ only in WXY, which is authorized for ΓF only,
# and ABCZ, which is authorized for ΓNF only.”
#
# The locality convention in §II.A is “up to a unitary on each site”; the
# object compared in Supplementary Note 10.7 is “the code space, the support
# of the reduced state on the sites”.

import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from operator import itemgetter


STATEMENT = "For D ≥ 3 we do not know whether the codes of Theorem 1 are unique up to local unitaries."

WITNESS = json.loads(r'''{
  "D": 9,
  "pattern": "NF",
  "sites": ["A", "B", "C", "W", "X", "Y", "Z"],
  "points_in_site_order": [[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]],
  "subspace_definition": "For each listed group G (direct product of cyclic factors), span the vectors indexed by r in G: D^(-3/2) times the sum over u,v,w in G of the seven-site basis ket whose entry at point (i,j,k) is r+i*u+j*v+k*w in G. Encode group elements in mixed radix with the first factor least significant.",
  "codes": [
    {"cyclic_factors":[9], "matching_count":59049, "normalized_contraction":"1/4782969"},
    {"cyclic_factors":[3,3], "matching_count":531441, "normalized_contraction":"1/531441"}
  ],
  "invariant": "Contract three ket and three bra copies of the purification with r at R; bra site i of copy t equals ket site i of copy (t+shift[i]) mod 3.",
  "shifts_in_RABCWXYZ_order": [0,1,1,1,2,2,2,0]
}''')

SITES = "ABCWXYZ"
LINES = tuple(map(frozenset, "ABW ACX BCY AYZ BXZ CWZ WXY".split()))


def group_table(factors, sign):
    """Table of x + sign*y in the specified mixed-radix labeling."""
    def combine(x, y):
        value, place = 0, 1
        for modulus in factors:
            x, a = divmod(x, modulus)
            y, b = divmod(y, modulus)
            value += place * ((a + sign * b) % modulus)
            place *= modulus
        return value

    elements = range(prod(factors))
    return [[combine(x, y) for y in elements] for x in elements]


def affine_words(points, add):
    # The slice at reference value r is the support of logical vector r.
    axes = [tuple(j for j, bit in enumerate(p, 1) if bit) for p in points]
    words = []
    for params in product(range(len(add)), repeat=4):  # r,u,v,w
        word = [params[0]]
        for selected in axes:
            value = params[0]
            for j in selected:
                value = add[value][params[j]]
            word.append(value)
        words.append(tuple(word))
    return words


def authorized(players, pattern):
    if pattern == "NF":
        if players == set("WXY"):
            return False
        if players == set("ABCZ"):
            return True
    return any(line <= players for line in LINES)


def code_error(words, d, pattern):
    # Bit 0 is R. Distinct physical words mean each logical vector has d^3
    # distinct terms of amplitude d^(-3/2), and their supports are disjoint.
    full = (1 << 8) - 1
    projection = [1]
    for mask in range(1, full + 1):
        coordinates = [j for j in range(8) if mask & (1 << j)]
        projection.append(len(set(map(itemgetter(*coordinates), words))))
    if projection[full ^ 1] != d**4:
        return "The displayed logical vectors do not form the specified orthonormal encoding."

    # The uniform support C is a subgroup: evaluation is a homomorphism.
    # Supplementary Lemma 1.5 gives 2^S(X) = |pr_X C| |pr_complement C| / |C|.
    # For the product alphabet the cyclic coordinates of a site stay together.
    exp_s = [Fraction(p * projection[full ^ m], len(words))
             for m, p in enumerate(projection)]
    if exp_s[1] != d:
        return "The reference is not maximally entangled with a code of the stated dimension."
    for mask in range(0, full + 1, 2):
        players = {s for j, s in enumerate(SITES, 1) if mask & (1 << j)}
        target = d**2 if authorized(players, pattern) else 1
        if exp_s[1] * exp_s[mask] != target * exp_s[mask | 1]:
            name = "".join(s for s in SITES if s in players) or "empty"
            return f"The set {name} fails the required mutual-information equality."
    return None


def contraction(words, shifts, subtract):
    # R,A,B,C determine an affine word: they give r,r+u,r+v,r+w.
    # The syndrome of x is its tail minus the affine completion of its head.
    # It is a homomorphism with kernel C, the support of the purification.
    completion = {w[:4]: w[4:] for w in words}
    if len(completion) != len(words):
        raise ArithmeticError("The affine completion from R,A,B,C is not unique.")

    profiles = Counter()
    for w in words:
        profile = []
        for j in range(3):
            piece = tuple(a if s == j else 0 for a, s in zip(w, shifts))
            tail = completion[piece[:4]]
            profile.append(tuple(subtract[a][b] for a, b in zip(piece[4:], tail)))
        profiles[tuple(profile)] += 1

    # Write the three kets uniquely as k, k+y, k-z with k,y,z in C.
    # If E_j keeps just the sites of shift j, bra t is forced to be
    # k + E_(1-t)y - E_(2-t)z (indices mod 3). All three bras belong to C
    # iff profile(y)[j] == profile(z)[j+1] for every j. There are |C|
    # independent choices of k, and each of the six amplitudes is |C|^(-1/2).
    matches = len(words) * sum(n * profiles[p[1:] + p[:1]]
                               for p, n in profiles.items())
    return matches, Fraction(matches, len(words)**3)


def decide(witness):
    d, pattern = witness["D"], witness["pattern"]
    if d < 3 or pattern not in ("F", "NF") or len(witness["codes"]) != 2:
        return False, "The witness does not supply a pair in the scope of the uniqueness question."
    if (pattern == "NF" and d % 2 == 0) or (pattern == "F" and d & (d - 1)):
        return False, "The stated dimension is excluded for this recovery pattern."

    names, points = witness["sites"], witness["points_in_site_order"]
    labeled = dict(zip(names, points))
    expected = dict(zip(SITES, [list(map(int, s))
                                for s in "100 010 001 110 101 011 111".split()]))
    if len(names) != 7 or len(points) != 7 or labeled != expected:
        return False, "The sites do not have the paper's labeled Fano-plane coordinates."
    shifts = tuple(s % 3 for s in witness["shifts_in_RABCWXYZ_order"])
    if len(shifts) != 8:
        return False, "The proposed contraction does not specify a permutation at every system."

    results = []
    for code in witness["codes"]:
        factors = code["cyclic_factors"]
        if any(m < 2 for m in factors) or prod(factors) != d:
            return False, "The group alphabet does not give the stated local dimension."
        words = affine_words([labeled[s] for s in SITES], group_table(factors, 1))
        error = code_error(words, d, pattern)
        if error is not None:
            return False, error
        results.append(contraction(words, shifts, group_table(factors, -1)))

    (n0, v0), (n1, v1) = results
    if v0 == v1:
        return False, "The recomputed contraction does not distinguish the two code spaces."

    # If a product of site unitaries maps one code space onto the other, it
    # maps their normalized projectors onto one another. Their purifications
    # then differ at most by those unitaries and a change of basis on R.
    # At every system U⊗U⊗U commutes with its copy permutation, including at R.
    return True, (
        f"Both codes encode one dimension-{d} qudit and satisfy the Γ{pattern} "
        f"access conditions on all 128 sets. Their local-unitary invariant values "
        f"are {v0} and {v1} ({n0} and {n1} matches), so even allowing a change of "
        f"logical basis the code spaces are inequivalent."
    )


if __name__ == "__main__":
    refutes, reason = decide(WITNESS)
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
