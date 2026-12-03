{
  "action": "synth",
  "reason": "The specialization argument gives a sufficient separation criterion but not a necessary one. A single VNP-complete family defined over every prime field would close that gap: P would be equivalent to this family's failure to lie in VP over ℚ̄ and over each algebraic closure of 𝔽_p.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Construct a universal Boolean-sum family U_N. After polynomial reindexing, every VNP family should be a projection of U_N obtained solely by substituting variables and field constants.",
    "why": "Avoid simulating arbitrary gate lists directly: repeated squaring can give exponential degree in the universal parameters. Instead, degree-one gate components are linear forms. For d ≥ 2, induction on the gate index puts each degree-d component in the span of products of lower positive-degree components whose degrees sum to d. Terms involving a degree-zero component merely scale an earlier degree-d component.",
    "compute": "Formalize the span lemma first. Use one universal slot per gate and positive degree, with fresh coefficients for each linear combination. Prove total degree ≤ 3d−1 per slot, counting coefficient variables, and polynomial gate count. Sum over N witness bits, inserting ∏ᵢ(1−tᵢyᵢ): specialize tᵢ to zero for used bits and one for unused bits so padding preserves the sum even in characteristic two. Then prove projection completeness and combine it with field specialization. This gives an exact target, not a lower bound."
  }
}
