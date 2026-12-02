{
  "action": "team",
  "reason": "The equality case makes small-field corrections worth testing. A new target is F₄(2) on cosets of Sp₈(2): the corresponding Weyl-group action has derangement proportion 1/3, but that is not a lower bound at q=2. Two independent exact searches can run alongside it.",
  "hypothesis": {
    "idea": "Test F₄(2)/Sp₈(2), the remaining sporadic maximal-subgroup actions, and PSU₆(2) and PSU₉(2) on nonsingular lines.",
    "why": "For the first action, W(F₄)/W(D₄) ≅ S₃ and W(B₄) maps to a point stabilizer, so the two 3-cycles account for the Weyl derangements. The sporadic search so far gives few exact values, while both unitary dimensions were omitted because the determinant constraint matters.",
    "compute": "For F₄(2) and the sporadics, use actual coset permutation characters or verified subgroup class fusions. For each action sum 1/|C_G(x)| over the omitted classes. For the unitary actions, count in SUₙ(2), retaining determinant one and excluding size-one Jordan blocks at every scalar eigenvalue; quotienting by the scalar center preserves the proportion. For any fraction A/B below the bound, return the class or cycle-index certificate and verify 325A < 89B."
  }
}
