```python
# Remark 20 (The bound is sharp in practice). Empirical data suggest that Theorem 16 is the
# best possible. For instance, runs with exactly ⌊(k−1)/4⌋ gaps were observed for k = 245, 297, 333
# (where k ≡ 1) and for k = 288, 320, 340 (where k ≡ 0). Proving that such maximal runs always
# occur would be a nice exercise in experimentation, but maybe a hard one in theory!
#
# Fix an integer k ≥ 1 and start a sequence x₁, x₂, . . . of elements of Z/3 = {0, 1, 2} with
#     x₁ = x₂ = · · · = xₖ₋₁ = 0,     xₖ = 1.
# We continue it with one of three rules (all arithmetic mod 3):
#     (A)    xₙ = xₙ₋₁ + x²ₙ₋ₖ,
#
# As in the main paper, fix k ≥ 2 and let x₁, x₂, · · · ∈ Z/3 be given by
#     x₁ = · · · = xₖ₋₁ = 0,     xₖ = 1,     xₙ = xₙ₋₁ + x²ₙ₋ₖ     (n ≥ k + 1).
#
# Definition 15. Let r ≥ k + 1 and g ≥ 1 be integers. We say that x has a run of zeros spaced
# exactly 4 apart, with g gaps, starting at r, if
#     1. xr = xr+4 = xr+8 = · · · = xr+4g = 0, and
#     2. xn ≠ 0 for every other n with r < n < r + 4g.
# In words: the g + 1 positions r, r + 4, . . . , r + 4g are zeros, there are no other zeros between r
# and r + 4g, and so the gap between each pair of consecutive zeros in this stretch is exactly 4.
# The number g counts the gaps, not the zeros.
#
# We ask for r ≥ k + 1 so that (1) holds for every step inside the run. (Every step n we use
# satisfies n > r ≥ k + 1.) Nothing is assumed about what happens before r or after r + 4g, so
# the run need not be maximal.
#
# Theorem 16. Suppose k ≡ 0 or k ≡ 1 (mod 4). Then every run of zeros spaced exactly 4 apart
# (in the sense of Definition 15) has at most ⌊(k − 1)/4⌋ gaps, that is,
#     g ≤ ⌊(k − 1)/4⌋.

import json

PAPER_STATEMENT = (
    "Remark 20 (The bound is sharp in practice). Empirical data suggest that Theorem 16 is the "
    "best possible. For instance, runs with exactly ⌊(k−1)/4⌋ gaps were observed for k = 245, 297, 333 "
    "(where k ≡ 1) and for k = 288, 320, 340 (where k ≡ 0). Proving that such maximal runs always "
    "occur would be a nice exercise in experimentation, but maybe a hard one in theory!"
)

WITNESS = json.loads("""{
    "k": 77,
    "g": 19,
    "equal_block_starts": [8269, 13028],
    "repeated_block": [
        0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 2, 0, 1, 1, 1, 2, 0, 0, 1, 2,
        0, 1, 2, 2, 0, 1, 2, 2, 0, 1, 1, 1, 1, 1, 2, 0, 0, 1, 2, 0,
        0, 1, 2, 2, 2, 0, 1, 1, 1, 2, 0, 1, 2, 0, 0, 1, 2, 2, 2, 0,
        1, 1, 1, 2, 0, 0, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 2
    ]
}""")


def decide(w):
    k, g = w["k"], w["g"]
    if k < 2 or k % 4 not in (0, 1):
        return False, f"k = {k} is outside the hypotheses of Theorem 16."
    if g < 1 or g != (k - 1) // 4:
        return False, f"g = {g} is not a positive gap count attaining the bound for k = {k}."

    a, b = w["equal_block_starts"]
    block = w["repeated_block"]
    if not 1 <= a < b or len(block) != k:
        return False, "The certificate does not specify two ordered one-based starts of a full k-term block."

    period = b - a
    # If the blocks agree, all starts from max(a, k+1) onward reduce to one period.
    stop = max(a, k + 1) + period
    last = max(b + k - 1, stop - 1 + 4 * g)
    x = [0] * k + [1]  # x[0] is unused; x[k] is the initial 1.
    for n in range(k + 1, last + 1):
        x.append((x[n - 1] + x[n - k] ** 2) % 3)

    if not (x[a:a + k] == block == x[b:b + k]):
        return False, "The supplied block does not match recurrence (A) at both claimed one-based starts."

    for r in range(k + 1, stop):
        if all((x[r + j] == 0) == (j % 4 == 0) for j in range(4 * g + 1)):
            return False, f"The run starting at r = {r} attains the bound of {g} gaps for k = {k}."

    return True, (
        f"For k = {k}, the equal {k}-term blocks force repetition every {period} terms from index {a}, "
        f"and no start from {k + 1} through {stop - 1} gives {g} consecutive gaps of 4. "
        "These starts cover the prefix and every periodic phase, refuting “always occur” "
        "but not the upper bound or the reported examples."
    )


if __name__ == "__main__":
    refutes, reason = decide(WITNESS)
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
