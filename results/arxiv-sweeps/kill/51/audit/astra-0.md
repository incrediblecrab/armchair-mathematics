{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Remark 20 (The bound is sharp in practice). Empirical data suggest that Theorem 16 is the best possible. For instance, runs with exactly ⌊(k−1)/4⌋ gaps were observed for k = 245, 297, 333 (where k ≡ 1) and for k = 288, 320, 340 (where k ≡ 0). Proving that such maximal runs always occur would be a nice exercise in experimentation, but maybe a hard one in theory!",
  "reason": "The witness refutes Remark 20’s suggestion that “such maximal runs always occur”, not Theorem 16’s upper bound; the quoted remark neither records nor excludes k = 77 and cites no source for the question. Section 6 (“The setting”) specifies “fix k ≥ 2” and “x₁ = ··· = xₖ₋₁ = 0, xₖ = 1, xₙ = xₙ₋₁ + xₙ₋ₖ² (n ≥ k + 1)” in “Z/3”, matching the replay. Theorem 16 assumes “k ≡ 0 or k ≡ 1 (mod 4)” and gives “at most ⌊(k − 1)/4⌋ gaps”: the bound is zero at k = 4 and 19 at k = 77 = 4·19 + 1. Definition 15 specifies “r ≥ k + 1 and g ≥ 1” and “there are no other zeros between r and r + 4g”, so the target at k = 77 is exactly 20 zeros four apart in a 77-term window starting at r ≥ 78. Equal 77-term states force a period of 13028 − 8269 = 4759 from index 8269 onward, so the checker’s negative scan from 78 through 13027 covers both the transient and every periodic starting phase.",
  "check_next": "Independently replay rule (A) through index 13104, compare all 77 entries of the blocks starting at 8269 and 13028, and check every start from 78 through 13027 inclusive, retaining windows that cross the period boundary."
}
