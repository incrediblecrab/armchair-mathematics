```python
# Sayantika Mondal, arXiv:2610.09102v1, §7.2:
#
# Conjecture 7.7 (Petrie independence). As g → ∞ the face condition is asymptotically
# independent of the Petrie cycle type: for every fixed doubled cycle type θ ∈ DN ,
#
#     Pr[τ ∈ Cθ | φ ∈ CN ] = Pr[τ ∈ Cθ ] (1 + o(1)).
#
# Equivalently Rg → 1, i.e. ρU ∼ pg .
#
# Hypotheses and conventions (formulas linearized):
#
# Theorem 3.5: “Let g ≥ 2 and N = 8g − 4.”
# §3.3: “A labelling of the half-edges by [N] = {1, . . . , N} is an arbitrary
# choice of coordinates”
# §1.2: “Throughout, N := 8g−4, and σ, α ∈ S_N are permutations of the half-edge
# set [N] of cycle types 4^(2g−1) and 2^(4g−2) respectively (conjugacy classes
# C_σ, C_α); φ := σα is the face permutation and τ := σ²α the Petrie permutation.
# We write C_N for the class of N-cycles and C_{(N/2)²} for the class of
# permutations with two cycles of length N/2.”
# Definition 2.1: “We say G is 4-regular if every σ-orbit has length 4, and
# unicellular if φ is a single cycle. Here and throughout, a product σα
# of permutations means “apply α first, then σ”.”
# Lemma 2.6: “The cycle type of τ = σ²α is a doubled partition:
# every length occurs with even multiplicity.”
# §7.1: “By Lemmas 2.5–2.6, τ always lies in the set D_N ⊂ A_N of
# even permutations with doubled cycle type; the next two statements describe
# its law there.”
# §4: “A_g := #{(σ, α) ∈ C_σ × C_α : σα ∈ C_N},
# p_g := A_g/(|C_σ||C_α|) = Pr_{σ,α}[σα ∈ C_N].”
# Theorem 7.3: “Consequently, for (σ, α) uniform on C_σ × C_α,
# Pr[τ ∈ C_{(N/2)²}] = q_g exactly.”
# §7.1: “Define the conditional single-curve probability and the ratio
# P_g := Pr[τ ∈ C_{(N/2)²} | φ ∈ C_N],    R_g := P_g/q_g.”
# “By simultaneous-conjugation invariance (§3.3) we may fix α = α₀ ∈ C_α and
# let σ be uniform on C_σ. For a matching β ∈ C_α set
# ρ(β) := Pr_{σ∈C_σ}[φ = σα₀ ∈ C_N | σ² = β],
# well defined because the squaring fibers are uniform (Lemma 7.2). Let
# H_n := Cent_{S_N}(α₀) ≅ Z₂ ≀ S_n be the hyperoctahedral group, n = N/2.”
# “The H_n-orbits on matchings are the coset types of the Gelfand pair (S_N, H_n),
# indexed by partitions λ ⊢ n, where λ records the half-lengths of the connected
# components of β ∪ α₀ (equivalently, βα₀ has cycle type λ ∪ λ) [15, Ch. VII].
# The orbit of coset type (n) consists of those β with β ∪ α₀ connected, i.e.
# βα₀ ∈ C_{(N/2)²}; write ρ_U for the (constant) value of ρ there.”
# §7.2: “Conjecture 7.8 is the case θ = (N/2)² of Conjecture 7.7 combined
# with Lemma 7.4 and Theorem 5.9:”

import json
import re
from math import gcd

STATEMENT = (
    "Conjecture 7.7 (Petrie independence). As g → ∞ the face condition is "
    "asymptotically independent of the Petrie cycle type: for every fixed "
    "doubled cycle type θ ∈ DN , "
    "Pr[τ ∈ Cθ | φ ∈ CN ] = Pr[τ ∈ Cθ ] (1 + o(1)). "
    "Equivalently Rg → 1, i.e. ρU ∼ pg ."
)

WITNESS = json.loads(r'''{
  "domain": "Every integer g >= 2; m = 2*g-1; N = 4*m",
  "theta_N": {"cycle_length": 1, "multiplicity": "N"},
  "labels": "4*i+j+1 for 0 <= i < m and 0 <= j < 4; row arithmetic modulo m",
  "sigma": "(i,j) -> (i,(j+1) mod 4)",
  "unique_alpha_for_theta_N": "(i,j) -> (i,(j+2) mod 4)",
  "alpha_for_F": "For every i, pair (i,0) with (i+1,2) and (i,1) with (-i,3)",
  "ratio": 0
}''')


class InvalidWitness(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidWitness(reason)


def fields(pattern, text):
    match = re.fullmatch(pattern, text)
    require(match is not None, f"Unrecognized witness formula: {text}")
    return match.groups()


# Entry j = (s, b, k) represents (i,j) -> (s*i+b mod m, k).
# Keeping integer coefficients computes the map for all m at once.
def rotation(text, width):
    step, modulus = map(int, fields(r"\(i,j\) -> \(i,\(j\+(\d+)\) mod (\d+)\)", text))
    require(modulus == width, "The rotation modulus disagrees with the labelling.")
    return tuple((1, 0, (j + step) % width) for j in range(width))


def matching(text, width):
    (pairs,) = fields(r"For every i, pair (.+)", text)
    p = [None] * width
    for pair in pairs.split(" and "):
        j, neg, delta, k = fields(r"\(i,(\d+)\) with \((-?)i([+-]\d+)?,(\d+)\)", pair)
        j, k = int(j), int(k)
        require(j < width and k < width and j != k and p[j] is None and p[k] is None,
                "The proposed column pairs are not disjoint pairs of valid columns.")
        s, b = (-1 if neg else 1), int(delta or 0)
        p[j], p[k] = (s, b, k), (s, -s * b, j)
    require(None not in p, "The proposed pairing leaves a column unmatched.")
    return tuple(p)


def compose(left, right):
    result = []
    for s, b, k in right:
        t, c, dest = left[k]
        result.append((t * s, t * b + c, dest))
    return tuple(result)


def first_column_return(p):
    s, b, j = 1, 0, 0
    for length in range(1, len(p) + 1):
        t, c, j = p[j]
        s, b = t * s, t * b + c
        if j == 0:
            return length, s, b
    raise InvalidWitness("The induced column map is not a permutation.")


def one_face_values(p, slope, intercept):
    """Exact set of one-face truth values for m = slope*g + intercept, m >= 3."""
    length, sign, shift = first_column_return(p)
    if length != len(p):
        return {False}  # An entire column is outside the orbit.
    if sign == -1 or shift == 0:
        return {False}  # A reflection or identity cannot be transitive on m >= 3 rows.
    # The first return translates by shift. Its orbit has m/gcd(m,shift) rows.
    # All genus residues modulo |shift| occur on the infinite integer tail.
    return {gcd(slope * r + intercept, shift) == 1 for r in range(abs(shift))}


def verify(w):
    lower, slope, intercept, width = map(int, fields(
        r"Every integer g >= (\d+); m = (\d+)\*g([+-]\d+); N = (\d+)\*m", w["domain"]))
    stride, columns = map(int, fields(
        r"(\d+)\*i\+j\+1 for 0 <= i < m and 0 <= j < (\d+); row arithmetic modulo m",
        w["labels"]))
    require(lower >= 2 and stride == columns == width == 4
            and (width * slope, width * intercept) == (8, -4),
            "The domain or half-edge labels disagree with the paper.")
    require(w["theta_N"] == {"cycle_length": 1, "multiplicity": "N"} and width % 2 == 0,
            "The proposed type is not the doubled identity type on these labels.")

    ident = tuple((1, 0, j) for j in range(width))
    sigma = rotation(w["sigma"], width)
    only = rotation(w["unique_alpha_for_theta_N"], width)
    face_alpha = matching(w["alpha_for_F"], width)

    require(first_column_return(sigma) == (4, 1, 0),
            "The proposed sigma is not a four-cycle on each row.")
    for alpha in (only, face_alpha):
        require(compose(alpha, alpha) == ident and
                all(k != j for j, (_, _, k) in enumerate(alpha)),
                "A proposed alpha fails the fixed-point-free involution check.")

    # Fixing sigma loses no probability information: conjugating any other
    # sigma to this one bijects the matchings and preserves both cycle types.
    # The identity class is a singleton, so cancellation in sigma² alpha = id
    # leaves exactly one possible alpha, not merely one example.
    require(compose(compose(sigma, sigma), only) == ident,
            "The proposed matching does not give the identity Petrie permutation.")
    require(one_face_values(compose(sigma, face_alpha), slope, intercept) == {True},
            "The face witness does not certify a nonempty conditioning event in every genus.")
    require(one_face_values(compose(sigma, only), slope, intercept) == {False},
            "The identity matching does not exclude one face throughout the stated domain.")

    # With T the identity event and F the face event among the matchings,
    # |T|=1, |F|>=1, |T intersect F|=0. Thus the relative probability is
    # |T intersect F| * |C_alpha| / (|T| * |F|) = 0, with no division by zero.
    require(w["ratio"] == 0, "The claimed ratio disagrees with the computed zero ratio.")


if __name__ == "__main__":
    try:
        verify(WITNESS)
    except InvalidWitness as error:
        refutes, reason = False, str(error)
    else:
        refutes = True
        reason = (
            "The identity type 1^N has positive probability but forces α=σ² and hence "
            "φ=σ³, which has m four-cycles. The face witness has one face because φ⁴ "
            "adds 2 modulo odd m on column 0, so the ratio is 0 for every g≥2, "
            "refuting the all-types formula without deciding the special limit Rg→1."
        )
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
