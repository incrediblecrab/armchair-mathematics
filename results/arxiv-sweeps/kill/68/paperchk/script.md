```python
# arXiv:2610.02833v1, p. 25:
# Question 9.3. Is 𝑓 (𝑛) = 𝑂(𝑛)? Is 𝑓 (𝑛) = ⌈(𝑛 + 1)/2⌉ for every 𝑛?
#
# Section 1, p. 1 (superscripts and subscripts linearized with ^ and _):
# Write [𝑛] = {1, . . . , 𝑛} and 2^[𝑛] for the family of all subsets of [𝑛]. For
# an integer 𝑘 ≥ 2, a 𝑘-colouring of 2^[𝑛] is a map 𝜒 : 2^[𝑛] → [𝑘], and a
# family ℱ ⊆ 2^[𝑛] is monochromatic if 𝜒 is constant on ℱ. The family ℱ is
# union-closed if 𝐴 ∪ 𝐵 ∈ ℱ whenever 𝐴, 𝐵 ∈ ℱ, and it is a sublattice if it
# is closed under both union and intersection. Erdős and Ulam asked how
# large a monochromatic family of either kind a colouring is forced to contain.
# Accordingly let
#   𝑓 (𝑛) = min_𝜒 max {|ℒ| : ℒ ⊆ 2^[𝑛] is a monochromatic sublattice},
#   𝐹_𝑘 (𝑛) = min_𝜒 max {|ℱ| : ℱ ⊆ 2^[𝑛] is a monochromatic union-closed family},
# where the first minimum is over all 2-colourings and the second over all
# 𝑘-colourings of 2^[𝑛], and write 𝐹 = 𝐹_2.
#
# Also on p. 1:
# A maximal chain ∅ ⊂ {1} ⊂ {1, 2} ⊂ · · · ⊂ [𝑛] has 𝑛 + 1 members, at least
# ⌈(𝑛 + 1)/2⌉ of them receive the same colour under a 2-colouring, and every
# subchain is a sublattice.

import json
from itertools import combinations

PAPER_STATEMENT = "Is 𝑓 (𝑛) = ⌈(𝑛 + 1)/2⌉ for every 𝑛?"

WITNESS = r'''{
  "n": 11,
  "h": 6,
  "code_ranges_by_block_count": {
    "5": [[1022, 1022], [991, 991], [511, 511], [1019, 1019]],
    "4": [[25, 25], [11, 11], [7, 7], [15, 15], [58, 58], [57, 57]],
    "3": [[0, 0]]
  },
  "decoding": "For each block count m and code in its inclusive ranges, choose 0<=r[0]<...<r[m]<=n. Start every member with {1,...,r[0]}. Block j is {r[j]+1,...,r[j+1]} for 0<=j<m. For each 0<=u<2^m add one member containing exactly the additional blocks indexed by set bits of u, provided that for every such bit j, u contains all bits of (code >> (j*(j-1)//2)) & ((1<<j)-1). Use families of size h+1 through 2h. These templates cover every balanced rank allocation in at least one colour."
}'''


def allowed_masks(m, code):
    required = [(code >> (j * (j - 1) // 2)) & ((1 << j) - 1)
                for j in range(m)]
    return [u for u in range(1 << m)
            if all(not (u & (1 << j)) or (u & need) == need
                   for j, need in enumerate(required))]


def decoded_families(w):
    for key, ranges in w["code_ranges_by_block_count"].items():
        m = int(key)
        templates = [allowed_masks(m, code)
                     for lo, hi in ranges for code in range(lo, hi + 1)]
        for r in combinations(range(w["n"] + 1), m + 1):
            # Bit i represents element i+1. Index u selects the blocks.
            member = [(1 << r[0]) - 1]
            for a, b in zip(r, r[1:]):
                block = (1 << b) - (1 << a)
                member += [s | block for s in member]
            for template in templates:
                yield {member[u] for u in template}


def decide(w):
    n, h = w["n"], w["h"]
    if n < 1 or n + 1 != 2 * h:
        return False, "The witness's balanced-chain reduction requires n + 1 = 2h."

    rank_bit = [1 << bin(s).count("1") for s in range(1 << n)]
    supports = set()
    for family in decoded_families(w):
        if not (h < len(family) <= 2 * h):
            continue
        if any((a | b) not in family or (a & b) not in family
               for a in family for b in family):
            return False, "A decoded family in the specified size range is not a sublattice."
        support = 0
        for member in family:
            support |= rank_bit[member]
        supports.add(support)

    # In an arbitrary colouring avoiding an (h+1)-member monochromatic
    # subchain, EVERY maximal chain has exactly h red and h blue members.
    # Take an insertion order beginning with P, then x,y. Swapping x,y
    # changes only P∪{x} into P∪{y}; equal red counts force equal colours.
    # Replacing one element at a time connects any two sets of equal size.
    # Thus every possible avoider colours whole ranks and has h red ranks.
    checked = 0
    for red_ranks in combinations(range(n + 1), h):
        red = sum(1 << k for k in red_ranks)
        if not any((support & red) in (0, support) for support in supports):
            return False, (
                f"With ranks {red_ranks} red and all others blue, no eligible decoded "
                f"sublattice is monochromatic. The witness therefore does not force f({n}) > {h}."
            )
        checked += 1

    return True, (
        f"Avoiding a monochromatic {h + 1}-member subchain requires every maximal chain "
        f"to split {h}–{h}, so swapping adjacent insertions forces equal colours within each rank. "
        f"All {checked} balanced rank colourings have a decoded monochromatic sublattice "
        f"of at least {h + 1} members, so f({n}) ≥ {h + 1} > {h}."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
