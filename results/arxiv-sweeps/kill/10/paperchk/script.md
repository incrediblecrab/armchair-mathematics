```python
# arXiv:2610.29846v1, §7, item 8, p. 48:
# As mentioned in the footnote to item 7, if two pattern-overlap combinations have
# different enumeration for 1-7 occurrences, for patterns of length up to 12, then they have
# different enumeration already for five occurrences. Is it possible that 5 is a cutoff for any
# pair of patterns, of arbitrary lengths, or that there is at least a small such bound that
# depends only on pattern length?
#
# Footnote to item 7:
# These results are from running programs to compute the numbers of permutations covered by each
# pattern for each possible overlap between 1 and K − 2, and up to at least 7 occurrences. In these data, any
# two pattern-overlap combinations whose enumerations differ for seven occurrences differ already for five
# occurrences. Overlap K − 1 is ignored, since that implies that a K-pattern π is increasing or decreasing,
# with exactly one permutation of each length n ≥ K covered by π. We have not tried to verify rigorously
# that our programming is correct, but comparisons with other methods of computing this have yielded no
# discrepancies.
#
# §2:
# As is habitual in combinatorics, we let [n] := {1, . . . , n} and denote by Sn the set of all
# bijections [n] → [n].
#
# Definition 2.1 (Permutations as words (the one-line notation)). We interpret elements
# of Sn as words of length n in the alphabet [n] formed of distinct letters. We write
# σ = σ1 . . . σn and refer to this as the one-line notation.
#
# Definition 2.2. Given words w and w′ of length ℓ on the alphabet [n], we say that w
# and w′ are order isomorphic, denoted w ∼ w′ , if for every i, j ∈ [ℓ], wi < wj if and only if
# wi′ < wj′ .
#
# §1:
# Given permutations π ∈ SK
# and σ ∈ Sn , an occurrence of the pattern π in σ is obtained by selecting entries of σ
# whose relative order is the same as that of π. If the selected entries are required to occupy
# consecutive positions, then π is called a consecutive pattern.
#
# Definition 2.5. A K-pattern is a consecutive permutation pattern π ∈ SK .
#
# Definition 2.6 (Pattern packing). Fix K ≥ 2, j ≥ 1, π a K-pattern, and 1 ≤ m < K.
# We say that a permutation σ ∈ Sn m-packs j occurrences of π or that σ (m, j)-packs
# π if n = K + (j − 1)(K − m) and σ contains occurrences of π starting in positions
# {1, 1 + d, 1 + 2d, . . . , 1 + (j − 1)d}, where d = K − m.
#
# Remark 2.7. Definition 2.6 does not preclude additional occurrences, outside of the
# regularly occurring ones.
#
# §3:
# Let Sπm (j) denote the set of permutations m-packing j occurrences of a K-pattern π.
#
# Definition 3.3. Let π be a K-pattern and m < K. Its m-prefix and m-suffix are
# p = p1 . . . pm = π1 . . . πm and s = s1 . . . sm = πK−m+1 . . . πK , respectively.
#
# Important convention: For a K-pattern, the overlap m is always taken to satisfy
# 1 ≤ m < K. For m ≤ K/2, we will generally take the m-prefix p and m-suffix s to be
# increasing and p1 < s1 , since any pattern can be transformed to adhere to that without
# affecting its enumerative properties. For a K-pattern with m > K/2, we will generally
# assume that 1 does not belong to the suffix, which can be accomplished by reversal if need
# be, since 1 can not belong to the intersection of p and s as we shall later show. We also
# always assume that, given a K-pattern π and overlap m, p and s are order isomorphic,
# since otherwise there are no permutations (m, j)-covered by π for j > 1.
#
# In our context we declare two pairs (π, m) and (π′, m′) to be
# Wilf equivalent if Sπm (j) and Sπ′m′ (j) have the same size for all j.

import json
from functools import lru_cache

PAPER_STATEMENT = (
    "As mentioned in the footnote to item 7, if two pattern-overlap combinations have "
    "different enumeration for 1-7 occurrences, for patterns of length up to 12, then they have "
    "different enumeration already for five occurrences. Is it possible that 5 is a cutoff for any "
    "pair of patterns, of arbitrary lengths, or that there is at least a small such bound that "
    "depends only on pattern length?"
)

WITNESS = r'''{
  "first_different_j": 6,
  "pairs": [
    {"pi": [5, 1, 10, 6, 2, 11, 7, 3, 12, 8, 4, 13, 9], "m": 10,
     "counts": [1, 4, 25, 196, 1764, 19188]},
    {"pi": [1, 5, 10, 13, 2, 6, 9, 12, 3, 7, 8, 11, 4], "m": 9,
     "counts": [1, 4, 25, 196, 1764, 17424]}
  ]
}'''


def positions_by_rank(word):
    return sorted(range(len(word)), key=word.__getitem__)


def packing_count(pi, m, j):
    k = len(pi)
    d = k - m
    n = k + (j - 1) * d
    predecessors = [0] * n
    chain = positions_by_rank(pi)

    # Each prescribed window imposes one chain in increasing VALUE order.
    # Shared positions are the same vertex; no other window is constrained.
    for t in range(j):
        start = t * d
        for lower, upper in zip(chain, chain[1:]):
            predecessors[start + upper] |= 1 << (start + lower)

    # Assigning 1,...,n to positions in a topological order gives exactly
    # one packing. Its inverse recovers that order, so none are counted twice.
    @lru_cache(maxsize=None)
    def extensions(remaining):
        if remaining == 0:
            return 1
        total = 0
        for v, pred in enumerate(predecessors):
            bit = 1 << v
            if remaining & bit and not (remaining & pred):
                total += extensions(remaining ^ bit)
        return total

    return extensions((1 << n) - 1)


def decide(pairs):
    counts = []
    for i, pair in enumerate(pairs, 1):
        pi, m = pair["pi"], pair["m"]
        k = len(pi)
        if k < 2 or sorted(pi) != list(range(1, k + 1)):
            return False, f"Pair {i} does not give a permutation of [K] with K >= 2."
        if not 1 <= m < k:
            return False, f"Pair {i} does not have an overlap in the range 1 <= m < K."
        if positions_by_rank(pi[:m]) != positions_by_rank(pi[-m:]):
            return False, f"Pair {i} does not have order-isomorphic m-prefix and m-suffix."
        if 2 * m > k and 1 in pi[-m:]:
            pi = pi[::-1]

        # Recompute the entire comparison in item 8, independently of both
        # the reported counts and the reported first index of disagreement.
        counts.append([packing_count(pi, m, j) for j in range(1, 8)])

    left, right = counts
    for j, (a, b) in enumerate(zip(left, right), 1):
        if a == b:
            continue
        if j <= 5:
            return False, f"The counts already differ at j={j} ({a} versus {b}), so they do not agree through five occurrences."
        parameters = " and ".join(f"({len(p['pi'])}, {p['m']})" for p in pairs)
        return True, (
            f"The admissible patterns with (K, m) = {parameters} have counts {left[:5]} "
            f"through five occurrences, but at j={j} their counts are {a} and {b}. "
            "This refutes the absolute cutoff of 5, not the observation for lengths up to 12 "
            "or the possibility of a length-dependent bound."
        )
    return False, "The counts agree through seven occurrences, so the supplied witness exhibits no later disagreement."


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS)["pairs"])
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
