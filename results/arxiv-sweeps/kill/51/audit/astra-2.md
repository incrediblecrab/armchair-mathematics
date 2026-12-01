{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Remark 20 (The bound is sharp in practice). Empirical data suggest that Theorem 16 is the best possible. For instance, runs with exactly ⌊(k−1)/4⌋ gaps were observed for k = 245, 297, 333 (where k ≡ 1) and for k = 288, 320, 340 (where k ≡ 0). Proving that such maximal runs always occur would be a nice exercise in experimentation, but maybe a hard one in theory!",
  "reason": "Remark 20’s “such maximal runs always occur” proposes universal attainment; the remark neither lists nor excludes 77 and cites no source for this question. Since 77 = 4·19 + 1, it meets Theorem 16’s hypothesis “k ≡ 0 or k ≡ 1 (mod 4)” with bound 19; the extraction also preserves Example 18’s “beyond index 4 there is not even one pair of consecutive zeros exactly 4 apart.” Definition 15 requires “r ≥ k + 1 and g ≥ 1” and “there are no other zeros between r and r + 4g”, so the target is exactly 20 zeros at offsets 0, 4, …, 76 in a window starting at r ≥ 78. The supplied block has 77 entries, and its first entry 0 and last entry 2 force the next term to be 2 + 0² ≡ 2 modulo 3. Equal full states at 8269 and 13028 force a period of 4759 from 8269 onward, so the negative scan from 78 through 13027 covers the transient and one complete cycle. This refutes the proposed universal attainment, not Theorem 16’s “at most ⌊(k − 1)/4⌋ gaps”.",
  "check_next": "Replay §6 (“The setting”), “x₁ = · · · = xₖ₋₁ = 0, xₖ = 1, xₙ = xₙ₋₁ + x²ₙ₋ₖ (n ≥ k + 1)”, modulo 3 through term 13104. Compare all 77 entries of the two states and test the exact zero pattern at every start from 78 through 13027 inclusive, retaining windows that cross the cycle boundary."
}
