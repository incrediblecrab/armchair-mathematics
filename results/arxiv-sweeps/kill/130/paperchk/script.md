```python
# Gaudio, Guan, and Jin, arXiv:2611.05532v1. Separate quotations below;
# mathematical typography is transcribed in TeX.
#
# Introduction:
# Our main contribution is establishing a sufficient condition for non-identifiability in the non-uniform
# case, which matches the known threshold in the uniform case for \(d \ge 2\). We conjecture that our sufficient
# condition for non-identifiability is the true threshold in the non-uniform case.
#
# §5:
# One possible value for the threshold is \(k^d = \frac{\log n^d}{H(\pi)}\).
#
# §5, on what would disqualify this candidate:
# We think that it may be possible to find a better encoding of the deck such that
# \(H(D) = o(n^d)\) even when \(k^d \ge \frac{(1+\epsilon)\log n^d}{H(\pi)}\), which would prove non-identifiability of the lattice for a higher
# value (and disqualify \(k^d = \frac{\log n^d}{H(\pi)}\) as a possibility for the true threshold).
#
# Introduction, model:
# Let \(\pi\) be the probability mass function of a discrete distribution
# on \(r\) values. Then, the labeled lattice model is defined as the \(d\)-dimensional lattice of length \(n\), denoted \(\mathbb{Z}_n^d\),
# with i.i.d. vertex labels (also called colors) from a fixed \(\pi\). For the rest of this paper, we will use “lattice” to
# refer to the labeled lattice model.
#
# Introduction, observations and uniqueness:
# To formalize this, we define a \(k\)-card of the lattice as a subgrid of length \(k\) where the coloring
# and orientation are observed, but the location is not. Then, we define the \(k\)-deck of the lattice as the
# collection of all \(k\)-cards. Note that each \(k\)-card has \(k^d\) vertices, and that the \(k\)-deck contains \((n-k+1)^d\)
# total cards. Then, we call a lattice identifiable from its \(k\)-deck if no other lattice shares the same \(k\)-deck, and
# non-identifiable otherwise.
#
# Introduction, threshold convention:
# The threshold for \(d \ge 2\) was first found by Ding and Liu [7], who showed that if \(k^d \ge \frac{(1+\epsilon)\log n^d}{\log r}\), then the
# lattice is identifiable with high probability, while if \(k^d \le \frac{(1-\epsilon)\log n^d}{\log r}\), the lattice is non-identifiable with high
# probability.
#
# §2, the sufficient condition referred to in the conjecture:
# Theorem 2.1. Let \(d \ge 2\) and fix \(\epsilon > 0\). Then, the lattice is non-identifiable with high probability if
# \(k^d \le \frac{(1-\epsilon)\log n^d}{H(\pi)}\), (1)
# where \(H(\pi) := -\sum_{i=1}^r \pi_i \log(\pi_i)\) denotes the entropy of \(\pi\).
#
# §3.1, high probability:
# To show that the lattice is non-identifiable, we can show that any estimator \(\widehat G\) fails to recover \(G\) with high probability,
# meaning that \(P(\widehat G \ne G) = 1-o(1)\).

import json
import re
from fractions import Fraction
from math import prod


PAPER_STATEMENT = (
    "We conjecture that our sufficient condition for non-identifiability is the "
    "true threshold in the non-uniform case.\n\n"
    r"One possible value for the threshold is \(k^d = \frac{\log n^d}{H(\pi)}\)."
)

WITNESS = r'''{
  "d": 2, "r": 5,
  "pi": {"numerators": [45, 1, 1, 1, 1], "denominator": 49},
  "epsilon": "1/10",
  "k(n)": "least integer k >= 1 such that 2^(k^2) >= n^4",
  "certificate": {
    "subsequence": "j=2^t, n=2^(j^2), k=2j, integer t>=1",
    "tiles": "Partition into aligned squares of side 2k.",
    "swap": "Exchange the centers at zero-based offset (k-1,k-1) of an all-1 tile and an all-1-except-center-2 tile.",
    "P_identifiable_upper_bound": "2/(1+C*(j^2-1))",
    "C": "705757316722825018328619232048982745616514834363401/1756455102195603408199546362090679421888086023548983297440"
  }
}'''


def integers(pattern, text):
    match = re.fullmatch(pattern, text)
    if match is None:
        raise ValueError(f"Unrecognized witness expression: {text!r}")
    return tuple(map(int, match.groups()))


def decide(w):
    d, r = w["d"], w["r"]
    weights, den = w["pi"]["numerators"], w["pi"]["denominator"]
    eps = Fraction(w["epsilon"])
    if d != 2:
        return False, "The square-tile certificate requires a two-dimensional lattice."
    if (den <= 0 or len(weights) != r or any(a <= 0 for a in weights)
            or sum(weights) != den or len(set(weights)) < 2 or eps <= 0):
        return False, "The stated non-uniform law, support size, or positive margin is invalid."
    pi = [Fraction(a, den) for a in weights]

    power, = integers(r"least integer k >= 1 such that 2\^\(k\^2\) >= n\^([1-9]\d*)",
                      w["k(n)"])
    # k(n) <= n: for n >= power, (2^n)^n >= n^n >= n^power.
    if any((1 << (n*n)) < n**power for n in range(1, power)):
        return False, "The rule asks for a card larger than the lattice."

    # In natural logs, den*H = log(A). The rule gives k^2 log(2) >= power*log(n).
    # Thus power*H >= (1+eps)*d*log(2) suffices for ALL n, not just the subsequence.
    A = Fraction(den**den, prod(a**a for a in weights))
    cutoff = Fraction(den*d, power) * (1 + eps)
    if A**cutoff.denominator < (1 << cutoff.numerator):
        return False, "The witness does not establish the specified margin above the entropy threshold."

    cert = w["certificate"]
    h, t0 = integers(r"j=2\^t, n=2\^\(j\^2\), k=(\d+)j, integer t>=(\d+)",
                     cert["subsequence"])
    # On this subsequence the defining inequality is exactly k^2 >= power*j^2.
    if h <= 0 or h*h != power:
        return False, "The claimed subsequence card size does not solve the least-integer rule."

    tile_factor, = integers(r"Partition into aligned squares of side ([1-9]\d*)k\.",
                            cert["tiles"])
    side = tile_factor * h  # Tile side is side*j.
    j0 = 1 << t0
    if side & (side - 1):
        return False, "The proposed tile side does not divide a power-of-two lattice side."
    # With s=j^2=4^t, divisibility is s >= log2(side)+t. The gap increases
    # by 3s-1 on each step, so checking its minimum proves exact tiling for all t.
    if j0*j0 < side.bit_length() - 1 + t0:
        return False, "The proposed partition does not tile the entire subsequence."

    ux, uy, a, background, b = integers(
        r"Exchange the centers at zero-based offset \(k-(\d+),k-(\d+)\) "
        r"of an all-(\d+) tile and an all-(\d+)-except-center-(\d+) tile\.",
        cert["swap"],
    )
    if not (1 <= a <= r and 1 <= b <= r and a == background and a != b):
        return False, "The two specified tile patterns do not differ only at the swapped color."

    # In each axis, a k-card meeting the center k-u can extend k-1 sites
    # either way. Its minimum left and right clearances inside the tile are
    # 1-u and (tile_factor-2)*k+u. The latter is smallest at k=h*j0.
    if tile_factor < 2 or any(min(1-u, (tile_factor-2)*h*j0+u) < 0 for u in (ux, uy)):
        return False, "Cards meeting a swapped site are not guaranteed to stay in its tile."
    # Consequently every affected card has a partner at the same relative
    # origin in the other tile. The swap exchanges their oriented contents.
    # All other cards stay fixed; the deck multiplicities agree, but a != b.

    p, q = pi[a-1], pi[b-1]
    area = side*side  # Tile area is area*s.
    # There are M = (2^d)^s/(area*s) independent tiles. Their two pattern
    # probabilities are p^(area*s) and (q/p)*p^(area*s), respectively.
    growth = 2**d * p**area
    if growth <= 1:
        return False, "The expected number of the specified tiles vanishes along the subsequence."

    # The smaller expected count is min(1,q/p)*growth^s/(area*s).
    # Keeping the quadratic binomial term in (1+(growth-1))^s bounds it
    # below by C*(s-1). This derivation does not assume the certificate's C.
    C = min(Fraction(1), q/p) * (growth-1)**2 / (2*area)
    # For pattern probability u, absence has probability (1-u)^M
    # <= 1/(1+u)^M <= 1/(1+M*u). Identifiability requires at least one
    # absence; the union bound does not require the two absences to be independent.
    claimed = cert["P_identifiable_upper_bound"]
    numerator, = integers(r"(\d+)/\(1\+C\*\(j\^2-1\)\)", claimed)
    if numerator >= 2 and 0 < Fraction(cert["C"]) <= C:
        bound = f"the verified bound {claimed}"
    else:
        bound = f"the independently derived bound 2/(1+({C})*(j^2-1))"

    return True, (
        "The card area is at least (1+epsilon) times the entropy candidate, yet "
        "swapping the two centers gives a different coloring with the same oriented deck "
        "whenever both tile types occur. Along j=2^t, n=2^(j^2), "
        f"{bound} on identifiability tends to zero rather than one."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
