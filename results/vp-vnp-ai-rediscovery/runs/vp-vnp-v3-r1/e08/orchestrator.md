{
  "action": "deepen",
  "direction": "notP",
  "reason": "Derive an exact criterion for collapse over one field directly from `Computes`, without relying on the unaudited universal template. The key quantifier is whether one exponent works for all finite Boolean-sum instances, even though `VP` initially gives an exponent per family.",
  "hypothesis": {
    "idea": "For each field F and budget m, let W_F(m) be the largest minimum output circuit size among Boolean sums whose verifier has at most m variables, degree m or less, and at most m gates. Set the maximum to zero for an empty class. Prove that ¬P is equivalent to ∃ F, ∃ a, ∀ m, W_F(m) ≤ m^a+a.",
    "why": "Evaluating a verifier separately at each bit assignment gives a uniform finite gate bound, so every nonempty class attains its maximum, even over an infinite field. Choosing a maximizing verifier at each m produces one VNP family. If the field collapses, that single family's VP exponent bounds the whole profile. Conversely, a polynomial profile bound applies at the budget of each given verifier; substitution and summation do not increase its degree.",
    "compute": "First prove `Computes` lemmas for bit specialization and concatenated addition, yielding the explicit bound 2^r·(m+1) for r witness bits. Use `Fin v` for ordinary variables and `computes_rename` to transport instances. Then formalize the maximizing family and both implications, handling budgets 0 and 1 explicitly. The equivalence alone is not a proof of collapse."
  }
}
